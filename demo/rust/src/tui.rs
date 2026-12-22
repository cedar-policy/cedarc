/*
 * Copyright Cedar Contributors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *      https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

//! The interactive demo: `demo tui <simple-dir> <large-dir> <work-dir> <cedarc>`.
//!
//! Seven steps: a title, then a small policy set (`<simple-dir>`) for the next five and a large
//! one (`<large-dir>`) for the last:
//!
//! 1. the title: the logo, a one-line description and the repository URL;
//! 2. the inputs: Cedar policies, schema, entities and requests;
//! 3. the compile: the calls of `cedarc`, one per key press, with their times and sizes;
//! 4. the compiled schema (`.cesc`), decoded;
//! 5. the programs (`.cepa`), disassembled next to the policies they come from;
//! 6. authorization of the requests, cedarx against cedar-policy, both validating;
//! 7. the race: both engines load the large set and authorize requests, live, then in slow motion.

use std::cell::Cell;
use std::io;
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::sync::atomic::Ordering;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use cedarx::{CompiledSchema, Op, PolicySet, Session, Store, UncheckedPolicySet, cedar, kind};
use cedarx_kernel::schema::{KSchema, SNode, Span, decode_schema};
use ratatui::Frame;
use ratatui::crossterm::event::{
    self, DisableMouseCapture, EnableMouseCapture, Event, KeyCode, KeyEventKind, KeyModifiers,
    MouseButton, MouseEventKind,
};
use ratatui::crossterm::execute;
use ratatui::layout::{Alignment, Constraint, Direction, Layout, Rect};
use ratatui::style::{Color, Modifier, Style};
use ratatui::symbols::Marker;
use ratatui::text::{Line, Span as TSpan};
use ratatui::widgets::{Axis, Block, Borders, Chart, Dataset, GraphType, Paragraph, Wrap};

use crate::Res;
use crate::race::{self, Prepared, Race, Sample};

const STEPS: [&str; 7] = [
    "Cedar Compiled Policies",
    "Inputs",
    "Compile with cedarc",
    "The compiled schema (.cesc)",
    "The compiled policies (.cepa)",
    "Authorize, validated",
    "Race: cedarx against cedar-policy",
];

// ----------------------------------------------------------------------------------------
// Styles and small formatters

const DIM: Style = Style::new().fg(Color::DarkGray);
const OK: Style = Style::new().fg(Color::Green);
const BAD: Style = Style::new().fg(Color::Red).add_modifier(Modifier::BOLD);
const KEY: Style = Style::new().fg(Color::Yellow).add_modifier(Modifier::BOLD);
const CX: Color = Color::Rgb(80, 220, 140);
const CP: Color = Color::Rgb(240, 150, 60);

fn s(t: impl Into<String>, st: Style) -> TSpan<'static> {
    TSpan::styled(t.into(), st)
}

fn num(n: u64) -> String {
    let t = n.to_string();
    let mut out = String::new();
    for (i, c) in t.chars().enumerate() {
        if i > 0 && (t.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

fn ms(ns: u64) -> String {
    let v = ns as f64 / 1e6;
    if v >= 100.0 {
        format!("{v:.0} ms")
    } else if v >= 10.0 {
        format!("{v:.1} ms")
    } else if v >= 0.1 {
        format!("{v:.2} ms")
    } else {
        format!("{:.0} µs", ns as f64 / 1e3)
    }
}

fn bytes_fmt(n: usize) -> String {
    if n >= 10_000 {
        format!("{:.1} KB", n as f64 / 1000.0)
    } else {
        format!("{n} bytes")
    }
}

// ----------------------------------------------------------------------------------------
// Cedar text, colored

const KEYWORDS: [&str; 22] = [
    "permit",
    "forbid",
    "when",
    "unless",
    "principal",
    "action",
    "resource",
    "context",
    "in",
    "is",
    "has",
    "like",
    "if",
    "then",
    "else",
    "true",
    "false",
    "entity",
    "namespace",
    "type",
    "appliesTo",
    "tags",
];

fn highlight_cedar(text: &str) -> Vec<Line<'static>> {
    text.lines().map(highlight_line).collect()
}

fn highlight_line(line: &str) -> Line<'static> {
    let mut out: Vec<TSpan<'static>> = Vec::new();
    let t = line.trim_start();
    if t.starts_with("//") {
        return Line::from(s(line.to_string(), DIM));
    }
    if t.starts_with('@') {
        return Line::from(s(line.to_string(), Style::new().fg(Color::Magenta)));
    }
    let cs: Vec<char> = line.chars().collect();
    let mut i = 0;
    while i < cs.len() {
        let c = cs[i];
        if c == '"' {
            let mut j = i + 1;
            while j < cs.len() && cs[j] != '"' {
                if cs[j] == '\\' {
                    j += 1;
                }
                j += 1;
            }
            let j = (j + 1).min(cs.len());
            out.push(s(
                cs[i..j].iter().collect::<String>(),
                Style::new().fg(Color::Green),
            ));
            i = j;
        } else if c.is_alphabetic() || c == '_' {
            let mut j = i;
            while j < cs.len() && (cs[j].is_alphanumeric() || cs[j] == '_') {
                j += 1;
            }
            let w: String = cs[i..j].iter().collect();
            let st = if KEYWORDS.contains(&w.as_str()) {
                Style::new().fg(Color::Cyan).add_modifier(Modifier::BOLD)
            } else if w.chars().next().is_some_and(|c| c.is_uppercase()) {
                Style::new().fg(Color::Yellow)
            } else {
                Style::new()
            };
            out.push(s(w, st));
            i = j;
        } else if c.is_ascii_digit() {
            let mut j = i;
            while j < cs.len() && cs[j].is_ascii_digit() {
                j += 1;
            }
            out.push(s(
                cs[i..j].iter().collect::<String>(),
                Style::new().fg(Color::LightBlue),
            ));
            i = j;
        } else {
            out.push(s(c.to_string(), Style::new()));
            i += 1;
        }
    }
    Line::from(out)
}

// ----------------------------------------------------------------------------------------
// The disassembly

fn op_color(m: &str) -> Color {
    let w = m.split_whitespace().next().unwrap_or("");
    match w {
        w if w.starts_with("jmp") => Color::Magenta,
        "trybeg" | "tryend" | "tryfal" => Color::Red,
        w if w.starts_with("setres") || w.starts_with("seterr") || w == "halt" || w == "haltpg" => {
            Color::Green
        }
        w if w.starts_with("ldvar") || w.starts_with("psh") => Color::Cyan,
        w if w.starts_with("get") || w.starts_with("has") || w.starts_with("ent") => Color::Yellow,
        _ => Color::White,
    }
}

/// The lines of a program: a header, then one instruction per line, a blank line before each
/// handler.
/// Where each instruction is in the listing, and where it can jump.
#[derive(Default)]
struct Meta {
    /// The line of the listing that holds instruction `pc`.
    row_of: Vec<usize>,
    /// The instructions `pc` can transfer control to: jump targets, switch entries and the
    /// default, the handler of `trybeg`.
    targets: Vec<Vec<usize>>,
}

fn jump_targets(op: &Op) -> Vec<usize> {
    let mut v: Vec<usize> = match op {
        Op::Jmp(t) | Op::JmpFalse(t) | Op::JmpTrue(t) | Op::TryBeg(t) => vec![*t as usize],
        Op::JmpAct(tbl, d) => tbl
            .iter()
            .map(|(_, t, _)| *t as usize)
            .chain([*d as usize])
            .collect(),
        Op::JmpUid(_, tbl, d) => tbl
            .iter()
            .map(|(_, t, _)| *t as usize)
            .chain([*d as usize])
            .collect(),
        _ => Vec::new(),
    };
    v.sort();
    v.dedup();
    v
}

fn listing<K: kind::Kind>(
    set: &UncheckedPolicySet<K>,
    bytes: usize,
    full: bool,
    title: &str,
) -> (Vec<Line<'static>>, Meta) {
    let md = set.metadata();
    let prog = set.program();
    let mut out = vec![
        Line::from(vec![
            s(title.to_string(), Style::new().add_modifier(Modifier::BOLD)),
            s(
                format!(
                    "   {} bytes, format version {}, {} policies",
                    num(bytes as u64),
                    md.version,
                    set.policies().len()
                ),
                DIM,
            ),
        ]),
        Line::from(s(
            format!(
                "{} instructions, {} literal bytes, max stack {}",
                prog.ops().len(),
                prog.lits.len(),
                prog.max_stack()
            ),
            DIM,
        )),
        Line::from(""),
    ];
    let slots = if full { Some(set.policies()) } else { None };
    let mut meta = Meta::default();
    for (pc, op) in prog.ops().iter().enumerate() {
        if matches!(op, Op::TryBeg(..)) {
            out.push(Line::from(""));
        }
        meta.row_of.push(out.len());
        meta.targets.push(jump_targets(op));
        let m = crate::mnemonic(op, &prog.lits);
        let (opc, rest) = m.split_once(' ').map_or((m.as_str(), ""), |(a, b)| (a, b));
        out.push(Line::from(vec![
            s(format!("{pc:>4}  "), DIM),
            s(
                format!("{opc:<7}"),
                Style::new().fg(op_color(&m)).add_modifier(Modifier::BOLD),
            ),
            s(format!("{rest:<38}"), Style::new()),
            s(format!(" ; {}", crate::comment(op, slots)), DIM),
        ]));
    }
    (out, meta)
}

// ----------------------------------------------------------------------------------------
// The compiled schema, decoded

fn span_str(b: &[u8], sp: &Span) -> String {
    let sl = b.get(sp.o..sp.o + sp.n).unwrap_or(&[]);
    let sl = if sl.len() >= 4
        && u32::from_le_bytes(sl[..4].try_into().unwrap()) as usize == sl.len() - 4
    {
        &sl[4..]
    } else {
        sl
    };
    String::from_utf8_lossy(sl).into_owned()
}

fn uid_str(b: &[u8], sp: &Span) -> String {
    let sl = b.get(sp.o..sp.o + sp.n).unwrap_or(&[]);
    if sl.len() >= 4 {
        let tl = u32::from_le_bytes(sl[..4].try_into().unwrap()) as usize;
        if let (Some(ty), Some(rest)) = (sl.get(4..4 + tl), sl.get(4 + tl..)) {
            let rest = if rest.len() >= 4
                && u32::from_le_bytes(rest[..4].try_into().unwrap()) as usize == rest.len() - 4
            {
                &rest[4..]
            } else {
                rest
            };
            return format!(
                "{}::{:?}",
                String::from_utf8_lossy(ty),
                String::from_utf8_lossy(rest)
            );
        }
    }
    String::from_utf8_lossy(sl).into_owned()
}

fn node_str(k: &KSchema, i: u32, depth: usize) -> String {
    let Some(n) = k.nodes.get(i as usize) else {
        return "?".into();
    };
    match n {
        SNode::BoolAny | SNode::BoolTrue | SNode::BoolFalse => "Bool".into(),
        SNode::Long => "Long".into(),
        SNode::Str => "String".into(),
        SNode::Entity(sp, _) => span_str(&k.bytes, sp),
        SNode::Set(e) => format!("Set<{}>", node_str(k, *e, depth + 1)),
        SNode::Record(fs) => {
            if fs.is_empty() {
                "{}".into()
            } else if depth > 2 {
                "{ … }".into()
            } else {
                let f: Vec<String> = fs
                    .iter()
                    .map(|f| {
                        format!(
                            "{}{}: {}",
                            span_str(&k.bytes, &f.key),
                            if f.req { "" } else { "?" },
                            node_str(k, f.node, depth + 1)
                        )
                    })
                    .collect();
                format!("{{ {} }}", f.join(", "))
            }
        }
        SNode::Decimal => "decimal".into(),
        SNode::Datetime => "datetime".into(),
        SNode::Duration => "duration".into(),
        SNode::Ip => "ipaddr".into(),
    }
}

fn schema_lines(cesc: &[u8]) -> Vec<Line<'static>> {
    let kw = Style::new().fg(Color::Cyan).add_modifier(Modifier::BOLD);
    let mut out = Vec::new();
    let k = match decode_schema(cesc.to_vec()) {
        Ok(k) => k,
        Err(_) => return vec![Line::from(s("the compiled schema does not decode", BAD))],
    };
    let id: String = cesc
        .get(8..16)
        .unwrap_or(&[])
        .iter()
        .map(|x| format!("{x:02x}"))
        .collect();
    out.push(Line::from(vec![
        s(
            format!("{} bytes", num(cesc.len() as u64)),
            Style::new().add_modifier(Modifier::BOLD),
        ),
        s(
            format!(
                "   magic {:?}   schema id {id}…",
                String::from_utf8_lossy(&cesc[..4.min(cesc.len())])
            ),
            DIM,
        ),
    ]));
    out.push(Line::from(s(
        format!(
            "{} type nodes, {} entity types, {} actions",
            k.nodes.len(),
            k.ets.len(),
            k.acts.len()
        ),
        DIM,
    )));
    out.push(Line::from(""));
    out.push(Line::from(s(
        "the bytes",
        Style::new().add_modifier(Modifier::BOLD),
    )));
    for (i, ch) in cesc.chunks(16).take(6).enumerate() {
        let hex: Vec<String> = ch.iter().map(|b| format!("{b:02x}")).collect();
        let asc: String = ch
            .iter()
            .map(|&b| {
                if (32..127).contains(&b) {
                    b as char
                } else {
                    '.'
                }
            })
            .collect();
        out.push(Line::from(s(
            format!("{:08x}  {:<47}  {asc}", i * 16, hex.join(" ")),
            DIM,
        )));
    }
    out.push(Line::from(s("…", DIM)));
    out.push(Line::from(""));
    out.push(Line::from(s("─".repeat(78), DIM)));
    out.push(Line::from(s(
        "the same bytes decoded by cedarx's schema reader, printed as Cedar schema declarations",
        Style::new().add_modifier(Modifier::BOLD),
    )));
    out.push(Line::from(""));
    for e in &k.ets {
        let anc: Vec<String> = e.ancestors.iter().map(|&a| node_str(&k, a, 0)).collect();
        let mut v = vec![
            s("entity ", kw),
            s(span_str(&k.bytes, &e.tyk), Style::new().fg(Color::Yellow)),
        ];
        if !anc.is_empty() {
            v.push(s(" in ", kw));
            v.push(s(format!("[{}]", anc.join(", ")), Style::new()));
        }
        v.push(s(format!("  {}", node_str(&k, e.attrs, 0)), Style::new()));
        if let Some(t) = e.tags {
            v.push(s(format!("  tags {}", node_str(&k, t, 0)), DIM));
        }
        out.push(Line::from(v));
    }
    out.push(Line::from(""));
    for a in &k.acts {
        let ps: Vec<String> = a.principals.iter().map(|&p| node_str(&k, p, 0)).collect();
        let rs: Vec<String> = a.resources.iter().map(|&p| node_str(&k, p, 0)).collect();
        let mut v = vec![
            s("action ", kw),
            s(uid_str(&k.bytes, &a.key), Style::new().fg(Color::Yellow)),
        ];
        if !a.ancestors.is_empty() {
            let an: Vec<String> = a.ancestors.iter().map(|x| uid_str(&k.bytes, x)).collect();
            v.push(s(" in ", kw));
            v.push(s(format!("[{}]", an.join(", ")), Style::new()));
        }
        out.push(Line::from(v));
        out.push(Line::from(s(
            format!(
                "    principal [{}]  resource [{}]  context {}",
                ps.join(", "),
                rs.join(", "),
                node_str(&k, a.context, 0)
            ),
            DIM,
        )));
    }
    out
}

// ----------------------------------------------------------------------------------------
// The state of the application

struct CompileStep {
    title: &'static str,
    cmd: String,
    note: &'static str,
    ran: Option<(f64, usize)>,
    /// The inputs cedarc read: file name and size in bytes.
    read: Vec<(&'static str, usize)>,
}

struct AuthRow {
    name: String,
    expect: Option<String>,
    x: String,
    c: String,
    x_det: String,
    x_ns: f64,
    c_ns: f64,
    agree: bool,
}

enum Prep {
    Pending,
    Ready(Prepared),
    Failed(String),
}

#[derive(PartialEq)]
enum RaceMode {
    Idle,
    Live,
    Replay,
}

struct Replay {
    w_ns: u64,
    slow: f64,
    cursor_ns: f64,
    paused: bool,
    log: bool,
    last: Instant,
}

const WINDOWS_MS: [u64; 11] = [2, 5, 10, 20, 50, 100, 200, 500, 1000, 2000, 6000];

struct App {
    cfg: (PathBuf, PathBuf, PathBuf, PathBuf),
    page: usize,
    scroll: [u16; 7],
    scroll_left: u16,
    focus_left: bool,
    show_decision: bool,
    // step 2
    policy_text: String,
    schema_text: String,
    entities_text: String,
    requests: Vec<(String, Option<String>)>,
    // step 3
    steps: Vec<CompileStep>,
    compile_err: Option<String>,
    // artifacts of the simple set
    full: Option<(Vec<u8>, UncheckedPolicySet<kind::FullProgram>)>,
    dec: Option<(Vec<u8>, UncheckedPolicySet<kind::DecisionProgram>)>,
    cesc: Option<Vec<u8>>,
    full_lines: Vec<Line<'static>>,
    full_meta: Meta,
    dec_meta: Meta,
    /// The selected instruction of the program on show, and the targets being flashed.
    sel: usize,
    flash: Option<(Instant, Vec<usize>)>,
    /// Set when drawing: the inside of the program pane.
    prog_rect: Cell<Rect>,
    dec_lines: Vec<Line<'static>>,
    schema_lines: Vec<Line<'static>>,
    // step 6
    auth: Vec<AuthRow>,
    auth_shown: usize,
    auth_done: bool,
    // step 7
    prep: Arc<Mutex<Prep>>,
    race: Option<Arc<Race>>,
    mode: RaceMode,
    replay: Replay,
    snap: Option<Snapshot>,
    last_err: Option<String>,
}

/// What the race recorded, once it is over.
struct Snapshot {
    samples: Vec<Sample>,
    x_phases: Vec<race::Phase>,
    c_phases: Vec<race::Phase>,
    x_first: u64,
    c_first: u64,
    x_total: u64,
    c_total: u64,
    end_ns: u64,
}

fn read_or(p: &Path) -> String {
    std::fs::read_to_string(p).unwrap_or_else(|e| format!("{}: {e}", p.display()))
}

impl App {
    fn new(simple: &Path, large: &Path, work: &Path, cedarc: &Path) -> Res<App> {
        let ex = crate::load(simple)?;
        let requests = ex
            .requests
            .iter()
            .map(|(n, _, e)| (n.clone(), e.clone()))
            .collect();
        let w = work.join("simple");
        let cedarc_s = cedarc.display().to_string();
        let sch = simple.join("schema.cedarschema").display().to_string();
        let pol = simple.join("policy.cedar").display().to_string();
        let steps = vec![
            CompileStep {
                title: "Compile schema",
                cmd: format!("cedarc schema --schema {sch} {0}/schema.cesc", w.display()),
                note: "Reads the Cedar schema text. Entity types, attributes and actions become tables. cedarx checks entities and requests against them.",
                ran: None,
                read: Vec::new(),
            },
            CompileStep {
                title: "Compile full program",
                cmd: format!(
                    "cedarc compile --full --policies {pol} --schema {sch} {0}/full.cepa",
                    w.display()
                ),
                note: "Reads the policy and schema text. One bytecode program for the whole policy set and every environment of the schema. Gives Cedar's decision and its determining policies.",
                ran: None,
                read: Vec::new(),
            },
            CompileStep {
                title: "Compile decision program",
                cmd: format!(
                    "cedarc compile --decision --policies {pol} --schema {sch} {0}/decision.cepa",
                    w.display()
                ),
                note: "The same policies, stopping at the first satisfied forbid or permit. Gives the decision only.",
                ran: None,
                read: Vec::new(),
            },
        ];
        let prep = Arc::new(Mutex::new(Prep::Pending));
        {
            let (prep, large, work, cedarc) = (
                prep.clone(),
                large.to_path_buf(),
                work.join("large"),
                cedarc.to_path_buf(),
            );
            std::thread::spawn(move || {
                let r = race::prepare(&large, &work, &cedarc);
                *prep.lock().unwrap() = match r {
                    Ok(p) => Prep::Ready(p),
                    Err(e) => Prep::Failed(e),
                };
            });
        }
        let _ = cedarc_s;
        Ok(App {
            cfg: (
                simple.to_path_buf(),
                large.to_path_buf(),
                work.to_path_buf(),
                cedarc.to_path_buf(),
            ),
            page: 0,
            scroll: [0; 7],
            scroll_left: 0,
            focus_left: false,
            show_decision: false,
            policy_text: read_or(&simple.join("policy.cedar")),
            schema_text: read_or(&simple.join("schema.cedarschema")),
            entities_text: read_or(&simple.join("entities.json")),
            requests,
            steps,
            compile_err: None,
            full: None,
            dec: None,
            cesc: None,
            full_lines: Vec::new(),
            full_meta: Meta::default(),
            dec_meta: Meta::default(),
            sel: 0,
            flash: None,
            prog_rect: Cell::new(Rect::default()),
            dec_lines: Vec::new(),
            schema_lines: Vec::new(),
            auth: Vec::new(),
            auth_shown: 0,
            auth_done: false,
            prep,
            race: None,
            mode: RaceMode::Idle,
            replay: Replay {
                w_ns: 0,
                slow: 1.0,
                cursor_ns: 0.0,
                paused: false,
                log: true,
                last: Instant::now(),
            },
            snap: None,
            last_err: None,
        })
    }

    fn work(&self) -> PathBuf {
        self.cfg.2.join("simple")
    }

    fn run_compile_step(&mut self, k: usize) -> Res<()> {
        let w = self.work();
        std::fs::create_dir_all(&w).map_err(|e| e.to_string())?;
        let sch = self.cfg.0.join("schema.cedarschema");
        let pol = self.cfg.0.join("policy.cedar");
        let len = |p: &Path| std::fs::metadata(p).map_or(0, |m| m.len() as usize);
        self.steps[k].read = if k == 0 {
            vec![("schema.cedarschema", len(&sch))]
        } else {
            vec![
                ("policy.cedar", len(&pol)),
                ("schema.cedarschema", len(&sch)),
            ]
        };
        let t = Instant::now();
        let mut cmd = std::process::Command::new(&self.cfg.3);
        let (name, out) = match k {
            0 => {
                cmd.arg("schema").arg("--schema").arg(&sch);
                ("schema", "schema.cesc")
            }
            1 => {
                cmd.args(["compile", "--full", "--policies"])
                    .arg(&pol)
                    .arg("--schema")
                    .arg(&sch);
                ("compile --full", "full.cepa")
            }
            _ => {
                cmd.args(["compile", "--decision", "--policies"])
                    .arg(&pol)
                    .arg("--schema")
                    .arg(&sch);
                ("compile --decision", "decision.cepa")
            }
        };
        let o = cmd
            .arg(w.join(out))
            .output()
            .map_err(|e| format!("{}: {e}", self.cfg.3.display()))?;
        if !o.status.success() {
            return Err(format!(
                "cedarc {name}: {}",
                String::from_utf8_lossy(&o.stderr)
            ));
        }
        let size = std::fs::metadata(w.join(out)).map_or(0, |m| m.len() as usize);
        self.steps[k].ran = Some((t.elapsed().as_secs_f64() * 1e3, size));
        Ok(())
    }

    /// Load the artifacts of the simple set once all three compile steps have run.
    fn load_artifacts(&mut self) -> Res<()> {
        let w = self.work();
        let cesc = std::fs::read(w.join("schema.cesc")).map_err(|e| e.to_string())?;
        self.schema_lines = schema_lines(&cesc);
        self.cesc = Some(cesc);
        let (b, set) = crate::load_set::<kind::FullProgram>(&w.join("full.cepa"))?;
        (self.full_lines, self.full_meta) = listing(
            &set,
            b.len(),
            true,
            "full program: result slot i holds the status of policy i",
        );
        self.full = Some((b, set));
        let (b, set) = crate::load_set::<kind::DecisionProgram>(&w.join("decision.cepa"))?;
        (self.dec_lines, self.dec_meta) = listing(
            &set,
            b.len(),
            false,
            "decision program: result slot 0 is 1 for allow",
        );
        self.dec = Some((b, set));
        Ok(())
    }

    /// Authorize every request of the simple set on both engines.
    fn run_authorize(&mut self) -> Res<()> {
        let w = self.work();
        let ex = crate::load(&self.cfg.0)?;
        let cesc = std::fs::read(w.join("schema.cesc")).map_err(|e| e.to_string())?;
        let schema = CompiledSchema::from_bytes(&cesc)
            .map_err(|e| e.to_string())?
            .into_shared();
        let cepa = std::fs::read(w.join("full.cepa")).map_err(|e| e.to_string())?;
        let set = PolicySet::from_bytes(&schema, &cepa).map_err(|e| e.to_string())?;
        let store = Store::from_cedar(&schema, &ex.entities).map_err(|e| e.to_string())?;
        let mut session = Session::new(&set, &store);
        let authorizer = cedar_policy::Authorizer::new();
        let mut out = cedarx::Response::default();
        // cedarc names the policies of a text input `policy0`, `policy1`, ... as cedar-policy does
        // when it parses the same text, so cedar-policy gets the text and not `load`'s `@id` names.
        let policies =
            cedar_policy::PolicySet::from_str(&crate::read(&self.cfg.0.join("policy.cedar"))?)
                .map_err(|e| format!("policies: {e}"))?;
        for (name, creq, expect) in &ex.requests {
            let req = cedar::request(creq).map_err(|e| e.to_string())?;
            let resp = session
                .is_authorized(&req)
                .map_err(|e| format!("{name}: {e}"))?;
            let cresp = authorizer.is_authorized(creq, &policies, &ex.entities);
            let x = if resp.decision == cedarx::Decision::Allow {
                "allow"
            } else {
                "deny"
            };
            let c = if cresp.decision() == cedar_policy::Decision::Allow {
                "allow"
            } else {
                "deny"
            };
            let mut xd: Vec<String> = resp.determining_ids(&set).map(str::to_string).collect();
            let mut cd: Vec<String> = cresp
                .diagnostics()
                .reason()
                .map(|i| i.to_string())
                .collect();
            xd.sort();
            cd.sort();
            let agree = x == c && xd == cd && expect.as_deref().is_none_or(|e| e == x);
            let x_ns = crate::per_call_ns(2000, || {
                session.is_authorized_into(&req, &mut out).unwrap();
                std::hint::black_box(&out);
            });
            let c_ns = crate::per_call_ns(2000, || {
                let q = cedar_policy::Request::new(
                    creq.principal().unwrap().clone(),
                    creq.action().unwrap().clone(),
                    creq.resource().unwrap().clone(),
                    cedar_policy::Context::empty(),
                    Some(&ex.schema),
                );
                // Requests with a context are timed with an empty one; only the decision of
                // the first call above is compared.
                std::hint::black_box(authorizer.is_authorized(
                    &q.unwrap_or_else(|_| creq.clone()),
                    &policies,
                    &ex.entities,
                ));
            });
            self.auth.push(AuthRow {
                name: name.clone(),
                expect: expect.clone(),
                x: x.into(),
                c: c.into(),
                x_det: if xd.is_empty() {
                    "-".into()
                } else {
                    xd.join(", ")
                },
                x_ns,
                c_ns,
                agree,
            });
        }
        Ok(())
    }

    fn prepared(&self) -> Option<Prepared> {
        match &*self.prep.lock().unwrap() {
            Prep::Ready(p) => Some(p.clone()),
            _ => None,
        }
    }

    fn start_race(&mut self) {
        let Some(p) = self.prepared() else { return };
        match race::start(&p, 6.0) {
            Ok(r) => {
                self.race = Some(r);
                self.mode = RaceMode::Live;
                self.snap = None;
                self.last_err = None;
            }
            Err(e) => self.last_err = Some(e),
        }
    }

    fn take_snapshot(&mut self) {
        let Some(r) = &self.race else { return };
        let samples = r.samples.lock().unwrap().clone();
        let end_ns = samples.last().map_or(0, |s| s.t_ns);
        self.snap = Some(Snapshot {
            x_phases: r.x.phases.lock().unwrap().clone(),
            c_phases: r.c.phases.lock().unwrap().clone(),
            x_first: r.x.first_ns.load(Ordering::Relaxed),
            c_first: r.c.first_ns.load(Ordering::Relaxed),
            x_total: r.x.count.load(Ordering::Relaxed),
            c_total: r.c.count.load(Ordering::Relaxed),
            samples,
            end_ns,
        });
    }

    fn start_replay(&mut self) {
        let Some(sn) = &self.snap else { return };
        let target = (sn.c_first.min(sn.end_ns) as f64 * 3.0) / 1e6;
        let idx = WINDOWS_MS
            .iter()
            .position(|&w| w as f64 >= target)
            .unwrap_or(WINDOWS_MS.len() - 1);
        self.set_window(idx);
        self.mode = RaceMode::Replay;
    }

    fn set_window(&mut self, idx: usize) {
        let w_ns = WINDOWS_MS[idx] * 1_000_000;
        self.replay.w_ns = w_ns;
        // The sweep takes 12 s of display time.
        self.replay.slow = (12.0e9 / w_ns as f64).max(1.0);
        self.replay.cursor_ns = 0.0;
        self.replay.paused = false;
        self.replay.last = Instant::now();
    }

    fn window_idx(&self) -> usize {
        WINDOWS_MS
            .iter()
            .position(|&w| w * 1_000_000 == self.replay.w_ns)
            .unwrap_or(0)
    }

    fn tick(&mut self) {
        if self.mode == RaceMode::Live
            && let Some(r) = &self.race
            && r.finished.load(Ordering::Acquire)
        {
            self.take_snapshot();
            if let Some(e) = self
                .race
                .as_ref()
                .and_then(|r| r.error.lock().unwrap().clone())
            {
                self.last_err = Some(e);
                self.mode = RaceMode::Idle;
            } else {
                self.start_replay();
            }
        }
        if self.mode == RaceMode::Replay && !self.replay.paused {
            let dt = self.replay.last.elapsed().as_nanos() as f64;
            self.replay.cursor_ns =
                (self.replay.cursor_ns + dt / self.replay.slow).min(self.replay.w_ns as f64);
        }
        self.replay.last = Instant::now();
    }

    // ------------------------------------------------------------------------------------
    // Keys

    fn next(&mut self) {
        match self.page {
            2 => {
                if let Some(k) = self.steps.iter().position(|s| s.ran.is_none()) {
                    match self.run_compile_step(k) {
                        Ok(()) => {}
                        Err(e) => self.compile_err = Some(e),
                    }
                    if self.steps.iter().all(|s| s.ran.is_some())
                        && let Err(e) = self.load_artifacts()
                    {
                        self.compile_err = Some(e);
                    }
                    return;
                }
            }
            5 => {
                if !self.auth_done {
                    if let Err(e) = self.run_authorize() {
                        self.compile_err = Some(e);
                    }
                    self.auth_done = true;
                    self.auth_shown = 1;
                    return;
                }
                if self.auth_shown < self.auth.len() {
                    self.auth_shown += 1;
                    return;
                }
            }
            6 => {
                if self.mode == RaceMode::Idle {
                    self.start_race();
                }
                return;
            }
            _ => {}
        }
        // Steps that need the compile wait for it.
        let need = matches!(self.page + 1, 3..=5);
        if need && self.steps.iter().any(|s| s.ran.is_none()) {
            return;
        }
        if self.page + 1 < STEPS.len() {
            self.page += 1;
        }
    }

    fn back(&mut self) {
        if self.page == 6 && self.mode == RaceMode::Live {
            return;
        }
        self.page = self.page.saturating_sub(1);
    }

    fn scroll_by(&mut self, d: i32) {
        let f = |v: &mut u16| *v = (*v as i32 + d).max(0) as u16;
        if self.page == 4 && self.focus_left {
            f(&mut self.scroll_left);
        } else {
            let p = self.page;
            f(&mut self.scroll[p]);
        }
    }

    fn meta(&self) -> &Meta {
        if self.show_decision {
            &self.dec_meta
        } else {
            &self.full_meta
        }
    }

    /// Scroll the program pane so that line `row` is on screen.
    fn show_row(&mut self, row: usize) {
        let h = self.prog_rect.get().height.max(1) as usize;
        let top = self.scroll[4] as usize;
        if row < top {
            self.scroll[4] = row.saturating_sub(1) as u16;
        } else if row >= top + h {
            self.scroll[4] = (row + 2).saturating_sub(h) as u16;
        }
    }

    /// Select instruction `pc` of the program on show.
    fn select(&mut self, pc: usize) {
        let n = self.meta().row_of.len();
        if n == 0 {
            return;
        }
        self.sel = pc.min(n - 1);
        let row = self.meta().row_of[self.sel];
        self.show_row(row);
    }

    /// Flash the targets of the selected instruction. If none is on screen, scroll to the first.
    fn flash_targets(&mut self) {
        let Some(ts) = self.meta().targets.get(self.sel).cloned() else {
            return;
        };
        if ts.is_empty() {
            return;
        }
        let rows: Vec<usize> = ts
            .iter()
            .filter_map(|t| self.meta().row_of.get(*t).copied())
            .collect();
        let h = self.prog_rect.get().height.max(1) as usize;
        let top = self.scroll[4] as usize;
        if !rows.iter().any(|&r| r >= top && r < top + h)
            && let Some(&r) = rows.first()
        {
            self.scroll[4] = r.saturating_sub(h / 2) as u16;
        }
        self.flash = Some((Instant::now(), ts));
    }

    fn click(&mut self, col: u16, row: u16) {
        let r = self.prog_rect.get();
        if self.page != 4 || col < r.x || col >= r.x + r.width || row < r.y || row >= r.y + r.height
        {
            return;
        }
        let line = (row - r.y) as usize + self.scroll[4] as usize;
        if let Some(pc) = self.meta().row_of.iter().position(|&x| x == line) {
            self.sel = pc;
            self.flash_targets();
        }
    }

    /// Returns false to quit.
    fn key(&mut self, code: KeyCode, mods: KeyModifiers) -> bool {
        if mods.contains(KeyModifiers::CONTROL) && code == KeyCode::Char('c') {
            return false;
        }
        match code {
            KeyCode::Char('q') | KeyCode::Esc => return false,
            KeyCode::Enter | KeyCode::Right | KeyCode::Char(' ') | KeyCode::Char('n')
                if !(self.page == 6
                    && self.mode == RaceMode::Replay
                    && code == KeyCode::Char(' ')) =>
            {
                self.next()
            }
            KeyCode::Left | KeyCode::Backspace | KeyCode::Char('p') => self.back(),
            KeyCode::Down | KeyCode::Char('j') => self.scroll_by(1),
            KeyCode::Up | KeyCode::Char('k') => self.scroll_by(-1),
            KeyCode::PageDown => self.scroll_by(15),
            KeyCode::PageUp => self.scroll_by(-15),
            KeyCode::Tab => self.focus_left = !self.focus_left,
            KeyCode::Char('d') if self.page == 4 => {
                self.show_decision = !self.show_decision;
                self.scroll[4] = 0;
                self.sel = 0;
                self.flash = None;
            }
            KeyCode::Char('J') if self.page == 4 => self.select(self.sel + 1),
            KeyCode::Char('K') if self.page == 4 => self.select(self.sel.saturating_sub(1)),
            KeyCode::Char('f') if self.page == 4 => self.flash_targets(),
            KeyCode::Char('r') if self.page == 6 && self.snap.is_some() => self.start_replay(),
            KeyCode::Char('R') if self.page == 6 && self.mode != RaceMode::Live => {
                self.mode = RaceMode::Idle;
                self.start_race();
            }
            KeyCode::Char(' ') if self.page == 6 && self.mode == RaceMode::Replay => {
                self.replay.paused = !self.replay.paused;
            }
            KeyCode::Char('+') | KeyCode::Char('=')
                if self.page == 6 && self.mode == RaceMode::Replay =>
            {
                self.replay.slow = (self.replay.slow / 2.0).max(1.0);
            }
            KeyCode::Char('-') if self.page == 6 && self.mode == RaceMode::Replay => {
                self.replay.slow *= 2.0;
            }
            KeyCode::Char('[') if self.page == 6 && self.mode == RaceMode::Replay => {
                let i = self.window_idx().saturating_sub(1);
                self.set_window(i);
            }
            KeyCode::Char(']') if self.page == 6 && self.mode == RaceMode::Replay => {
                let i = (self.window_idx() + 1).min(WINDOWS_MS.len() - 1);
                self.set_window(i);
            }
            KeyCode::Char('l') if self.page == 6 => self.replay.log = !self.replay.log,
            KeyCode::Char('0') if self.page == 6 && self.mode == RaceMode::Replay => {
                self.replay.cursor_ns = 0.0
            }
            _ => {}
        }
        true
    }
}

// ----------------------------------------------------------------------------------------
// Drawing

fn block(title: impl Into<String>) -> Block<'static> {
    Block::default()
        .borders(Borders::ALL)
        .border_style(Style::new().fg(Color::DarkGray))
        .title(TSpan::styled(
            format!(" {} ", title.into()),
            Style::new().add_modifier(Modifier::BOLD),
        ))
}

fn draw(f: &mut Frame, app: &App) {
    let area = f.area();
    let rows = Layout::default()
        .direction(Direction::Vertical)
        .constraints([
            Constraint::Length(1),
            Constraint::Min(5),
            Constraint::Length(1),
        ])
        .split(area);
    let mut title = vec![
        s(
            " cedarc + cedarx ",
            Style::new()
                .fg(Color::Black)
                .bg(Color::Cyan)
                .add_modifier(Modifier::BOLD),
        ),
        s("  ", Style::new()),
    ];
    for (i, n) in STEPS.iter().enumerate() {
        let st = if i == app.page {
            Style::new().add_modifier(Modifier::BOLD).fg(Color::Yellow)
        } else {
            DIM
        };
        title.push(s(format!("{}", i + 1), st));
        if i == app.page {
            title.push(s(format!(" {n}"), st));
        }
        title.push(s("  ", DIM));
    }
    f.render_widget(Paragraph::new(Line::from(title)), rows[0]);
    match app.page {
        0 => draw_title(f, rows[1]),
        1 => draw_inputs(f, app, rows[1]),
        2 => draw_compile(f, app, rows[1]),
        3 => draw_schema(f, app, rows[1]),
        4 => draw_programs(f, app, rows[1]),
        5 => draw_auth(f, app, rows[1]),
        _ => draw_race(f, app, rows[1]),
    }
    let keys: Vec<TSpan> = match app.page {
        0 => vec![
            s("Enter", KEY),
            s(" start   ", DIM),
            s("q", KEY),
            s(" quit", DIM),
        ],
        2 => vec![
            s("Enter", KEY),
            s(" run the next call   ", DIM),
            s("←", KEY),
            s(" back   ", DIM),
            s("q", KEY),
            s(" quit", DIM),
        ],
        4 => vec![
            s("Enter", KEY),
            s(" next   ", DIM),
            s("d", KEY),
            s(" full / decision   ", DIM),
            s("Tab", KEY),
            s(" policies / program   ", DIM),
            s("↑↓ PgUp PgDn", KEY),
            s(" scroll   ", DIM),
            s("J K", KEY),
            s(" select instruction   ", DIM),
            s("f", KEY),
            s(" flash its jump targets (or click it)   ", DIM),
            s("←", KEY),
            s(" back   ", DIM),
            s("q", KEY),
            s(" quit", DIM),
        ],
        5 => vec![
            s("Enter", KEY),
            s(" next request   ", DIM),
            s("↑↓", KEY),
            s(" scroll   ", DIM),
            s("←", KEY),
            s(" back   ", DIM),
            s("q", KEY),
            s(" quit", DIM),
        ],
        6 => match app.mode {
            RaceMode::Idle => vec![
                s("Enter", KEY),
                s(" start the race   ", DIM),
                s("←", KEY),
                s(" back   ", DIM),
                s("q", KEY),
                s(" quit", DIM),
            ],
            RaceMode::Live => vec![s("running…   ", DIM), s("q", KEY), s(" quit", DIM)],
            RaceMode::Replay => vec![
                s("space", KEY),
                s(" pause   ", DIM),
                s("+ -", KEY),
                s(" speed   ", DIM),
                s("[ ]", KEY),
                s(" window   ", DIM),
                s("l", KEY),
                s(" log / linear   ", DIM),
                s("0", KEY),
                s(" restart   ", DIM),
                s("R", KEY),
                s(" run again   ", DIM),
                s("q", KEY),
                s(" quit", DIM),
            ],
        },
        _ => vec![
            s("Enter", KEY),
            s(" next   ", DIM),
            s("↑↓", KEY),
            s(" scroll   ", DIM),
            s("←", KEY),
            s(" back   ", DIM),
            s("q", KEY),
            s(" quit", DIM),
        ],
    };
    f.render_widget(Paragraph::new(Line::from(keys)), rows[2]);
}

// ----------------------------------------------------------------------------------------
// Page 1: the logo of docs/figures/cedarc.svg, drawn with half blocks (two pixels per cell)

const LOGO_LIGHT: Color = Color::Rgb(0x71, 0xa6, 0x21);
const LOGO_DARK: Color = Color::Rgb(0x51, 0x73, 0x2f);
const LOGO_BROWN: Color = Color::Rgb(0xa6, 0x5c, 0x19);

const GLYPH_C: [&str; 14] = [
    "..######..",
    ".########.",
    "###....###",
    "###....###",
    "###.......",
    "###.......",
    "###.......",
    "###.......",
    "###.......",
    "###.......",
    "###....###",
    "###....###",
    ".########.",
    "..######..",
];
const GLYPH_E: [&str; 14] = [
    "#########.",
    "#########.",
    "###.......",
    "###.......",
    "###.......",
    "########..",
    "########..",
    "###.......",
    "###.......",
    "###.......",
    "###.......",
    "###.......",
    "#########.",
    "#########.",
];
const GLYPH_D: [&str; 14] = [
    "########..",
    "#########.",
    "###...####",
    "###....###",
    "###....###",
    "###....###",
    "###....###",
    "###....###",
    "###....###",
    "###....###",
    "###....###",
    "###...####",
    "#########.",
    "########..",
];
const GLYPH_A: [&str; 14] = [
    "...####...",
    "...####...",
    "..######..",
    "..######..",
    "..##..##..",
    ".###..###.",
    ".###..###.",
    ".###..###.",
    ".###..###.",
    ".########.",
    "##########",
    "###....###",
    "###....###",
    "###....###",
];
const GLYPH_R: [&str; 14] = [
    "#########.",
    "##########",
    "###....###",
    "###....###",
    "###....###",
    "##########",
    "#########.",
    "######....",
    "###.###...",
    "###..###..",
    "###...###.",
    "###...###.",
    "###....###",
    "###....###",
];

/// The logo as rows of pixels, `None` where transparent.
fn logo_pixels() -> Vec<Vec<Option<Color>>> {
    let letters = [
        (GLYPH_C, LOGO_LIGHT),
        (GLYPH_E, LOGO_LIGHT),
        (GLYPH_D, LOGO_LIGHT),
        (GLYPH_A, LOGO_LIGHT),
        (GLYPH_R, LOGO_LIGHT),
        (GLYPH_C, LOGO_BROWN),
    ];
    let w = letters.len() * 12 - 2;
    let mut px = vec![vec![None; w]; 22];
    // The bar: four segments, then the arrow, which is taller and ends in a point.
    let segs = [
        (0, 16, LOGO_LIGHT),
        (17, 16, LOGO_DARK),
        (34, 10, LOGO_LIGHT),
        (45, 10, LOGO_DARK),
    ];
    for (x0, len, c) in segs {
        for row in px.iter_mut().take(4) {
            for p in &mut row[x0..x0 + len] {
                *p = Some(c);
            }
        }
    }
    for (y, len) in [11, 12, 13, 13, 12, 11].into_iter().enumerate() {
        for p in &mut px[y][56..56 + len] {
            *p = Some(LOGO_BROWN);
        }
    }
    for (i, (g, c)) in letters.iter().enumerate() {
        for (y, row) in g.iter().enumerate() {
            for (x, b) in row.bytes().enumerate() {
                if b == b'#' {
                    px[8 + y][i * 12 + x] = Some(*c);
                }
            }
        }
    }
    px
}

/// Each cell shows two pixels, the top one in `▀` and the bottom one in `▄`; each pixel is
/// drawn `scale` cells wide and `scale` half cells tall.
fn logo_lines(scale: usize) -> Vec<Line<'static>> {
    let px = logo_pixels();
    let up: Vec<Vec<Option<Color>>> = px
        .iter()
        .flat_map(|r| {
            let r: Vec<_> = r
                .iter()
                .flat_map(|p| std::iter::repeat_n(*p, scale))
                .collect();
            std::iter::repeat_n(r, scale)
        })
        .collect();
    up.chunks(2)
        .map(|pair| {
            let bot = pair.get(1);
            let spans: Vec<TSpan> = (0..pair[0].len())
                .map(|x| match (pair[0][x], bot.and_then(|b| b[x])) {
                    (None, None) => s(" ", Style::new()),
                    (Some(t), None) => s("▀", Style::new().fg(t)),
                    (None, Some(b)) => s("▄", Style::new().fg(b)),
                    (Some(t), Some(b)) if t == b => s("█", Style::new().fg(t)),
                    (Some(t), Some(b)) => s("▀", Style::new().fg(t).bg(b)),
                })
                .collect();
            Line::from(spans)
        })
        .collect()
}

fn draw_title(f: &mut Frame, area: Rect) {
    let px = logo_pixels();
    let (w, h) = (px[0].len(), px.len());
    let text = 6;
    let scale = (1..=3)
        .rev()
        .find(|&k| w * k <= area.width as usize && h * k / 2 + text <= area.height as usize)
        .unwrap_or(1);
    let mut lines = logo_lines(scale);
    lines.push(Line::from(""));
    lines.push(Line::from(s(
        "A compiler and runtime for Cedar policies",
        Style::new().add_modifier(Modifier::BOLD),
    )));
    lines.push(Line::from(""));
    lines.push(Line::from(s(
        "https://github.com/cedar-policy/cedarc",
        Style::new()
            .fg(Color::Cyan)
            .add_modifier(Modifier::UNDERLINED),
    )));
    lines.push(Line::from(""));
    lines.push(Line::from(s("Enter to start", DIM)));
    let top = area.height.saturating_sub(lines.len() as u16) / 2;
    let r = Rect {
        y: area.y + top,
        height: area.height - top,
        ..area
    };
    f.render_widget(Paragraph::new(lines).alignment(Alignment::Center), r);
}

fn draw_inputs(f: &mut Frame, app: &App, area: Rect) {
    let cols = Layout::default()
        .direction(Direction::Horizontal)
        .constraints([Constraint::Percentage(52), Constraint::Percentage(48)])
        .split(area);
    f.render_widget(
        Paragraph::new(highlight_cedar(&app.policy_text))
            .block(block("policy.cedar"))
            .scroll((app.scroll[1], 0)),
        cols[0],
    );
    let right = Layout::default()
        .direction(Direction::Vertical)
        .constraints([Constraint::Percentage(50), Constraint::Percentage(50)])
        .split(cols[1]);
    f.render_widget(
        Paragraph::new(highlight_cedar(&app.schema_text)).block(block("schema.cedarschema")),
        right[0],
    );
    let nents = app.entities_text.matches("\"uid\"").count();
    let mut lines = vec![Line::from(vec![
        s("entities.json", Style::new().add_modifier(Modifier::BOLD)),
        s(format!("  {nents} entities"), DIM),
    ])];
    lines.push(Line::from(""));
    lines.push(Line::from(s(
        "requests.json",
        Style::new().add_modifier(Modifier::BOLD),
    )));
    for (n, e) in &app.requests {
        lines.push(Line::from(vec![
            s(format!("  {n:<30}"), Style::new()),
            s(
                e.clone().unwrap_or_default(),
                if e.as_deref() == Some("allow") {
                    OK
                } else {
                    Style::new().fg(Color::Red)
                },
            ),
        ]));
    }
    f.render_widget(
        Paragraph::new(lines).block(block("entities and requests")),
        right[1],
    );
}

fn draw_compile(f: &mut Frame, app: &App, area: Rect) {
    let mut lines: Vec<Line> = Vec::new();
    let next = app.steps.iter().position(|s| s.ran.is_none());
    for (i, st) in app.steps.iter().enumerate() {
        let mark = match (&st.ran, next == Some(i)) {
            (Some(_), _) => s("✔ ", OK),
            (None, true) => s("▶ ", KEY),
            _ => s("· ", DIM),
        };
        lines.push(Line::from(vec![
            mark,
            s(
                format!("{}. {}", i + 1, st.title),
                Style::new().add_modifier(Modifier::BOLD),
            ),
        ]));
        lines.push(Line::from(vec![
            s("    $ ", DIM),
            s(st.cmd.clone(), Style::new().fg(Color::Cyan)),
        ]));
        lines.push(Line::from(s(format!("    {}", st.note), DIM)));
        if let Some((t, n)) = st.ran {
            lines.push(Line::from(vec![
                s("    ", Style::new()),
                s(
                    format!("{t:.1} ms"),
                    Style::new().fg(Color::Yellow).add_modifier(Modifier::BOLD),
                ),
                s("   read ", DIM),
                s(
                    st.read
                        .iter()
                        .map(|(f, b)| format!("{f} {}", bytes_fmt(*b)))
                        .collect::<Vec<_>>()
                        .join(", "),
                    Style::new(),
                ),
                s(format!("   wrote {}", bytes_fmt(n)), Style::new()),
            ]));
        }
        lines.push(Line::from(""));
    }
    if let Some(e) = &app.compile_err {
        lines.push(Line::from(s(e.clone(), BAD)));
    }
    if next.is_none() {
        lines.push(Line::from(vec![
            s("All compiled. Press ", Style::new()),
            s("Enter", KEY),
            s(" to see the compiled schema.", Style::new()),
        ]));
    }
    f.render_widget(
        Paragraph::new(lines)
            .block(block("cedarc, the compiler"))
            .wrap(Wrap { trim: false }),
        area,
    );
}

fn draw_schema(f: &mut Frame, app: &App, area: Rect) {
    f.render_widget(
        Paragraph::new(app.schema_lines.clone())
            .block(block("schema.cesc, decoded"))
            .scroll((app.scroll[3], 0)),
        area,
    );
}

fn draw_programs(f: &mut Frame, app: &App, area: Rect) {
    let cols = Layout::default()
        .direction(Direction::Horizontal)
        .constraints([Constraint::Percentage(42), Constraint::Percentage(58)])
        .split(area);
    let (lt, rt) = if app.focus_left {
        ("policy.cedar  ◀ scrolling", "program")
    } else {
        ("policy.cedar", "program  ◀ scrolling")
    };
    f.render_widget(
        Paragraph::new(highlight_cedar(&app.policy_text))
            .block(block(lt))
            .scroll((app.scroll_left, 0)),
        cols[0],
    );
    let (lines, name) = if app.show_decision {
        (&app.dec_lines, "decision.cepa")
    } else {
        (&app.full_lines, "full.cepa")
    };
    let meta = app.meta();
    let mut lines = lines.clone();
    if let Some(&row) = meta.row_of.get(app.sel) {
        lines[row].style = Style::new().bg(Color::Rgb(50, 50, 90));
    }
    if let Some((t0, ts)) = &app.flash {
        let ms = t0.elapsed().as_millis();
        if ms < 1800 && (ms / 150) % 2 == 0 {
            for t in ts {
                if let Some(&row) = meta.row_of.get(*t) {
                    lines[row].style = Style::new().bg(Color::Yellow).fg(Color::Black);
                }
            }
        }
    }
    let blk = block(format!("{name}, {}", rt));
    app.prog_rect.set(blk.inner(cols[1]));
    f.render_widget(
        Paragraph::new(lines).block(blk).scroll((app.scroll[4], 0)),
        cols[1],
    );
}

fn draw_auth(f: &mut Frame, app: &App, area: Rect) {
    let mut lines: Vec<Line> = Vec::new();
    if !app.auth_done {
        lines.push(Line::from(vec![
            s("Press ", Style::new()),
            s("Enter", KEY),
            s(" to authorize the requests of requests.json.", Style::new()),
        ]));
        lines.push(Line::from(""));
        lines.push(Line::from(s(
            "cedarx: the compiled schema checks the entities once and each request on every call.",
            DIM,
        )));
        lines.push(Line::from(s(
            "cedar-policy: the schema validates the request on every call.",
            DIM,
        )));
    } else {
        lines.push(Line::from(s(
            format!(
                "{:<30} {:<7} {:<8} {:<8} {:<30} {:>10} {:>10}",
                "request",
                "expect",
                "cedarx",
                "cedar",
                "determining policies (cedarx)",
                "cedarx ns",
                "cedar ns"
            ),
            Style::new().add_modifier(Modifier::BOLD),
        )));
        for r in app.auth.iter().take(app.auth_shown) {
            let col = |d: &str| {
                if d == "allow" {
                    OK
                } else {
                    Style::new().fg(Color::Red)
                }
            };
            lines.push(Line::from(vec![
                s(format!("{:<30} ", r.name), Style::new()),
                s(
                    format!("{:<7} ", r.expect.clone().unwrap_or("-".into())),
                    DIM,
                ),
                s(format!("{:<8} ", r.x), col(&r.x)),
                s(format!("{:<8} ", r.c), col(&r.c)),
                s(format!("{:<30} ", r.x_det), Style::new()),
                s(format!("{:>10.0} ", r.x_ns), Style::new().fg(CX)),
                s(format!("{:>10.0} ", r.c_ns), Style::new().fg(CP)),
                if r.agree {
                    s(" ✔", OK)
                } else {
                    s(" MISMATCH", BAD)
                },
            ]));
        }
        if app.auth_shown == app.auth.len() {
            lines.push(Line::from(""));
            let all = app.auth.iter().all(|r| r.agree);
            lines.push(Line::from(if all {
                s(format!("All {} requests agree: decision and determining policies, and the expectation.", app.auth.len()), OK)
            } else {
                s("Some request disagrees.", BAD)
            }));
            lines.push(Line::from(s(
                "ns: time per call, including the check of the request against the schema.",
                DIM,
            )));
            lines.push(Line::from(vec![
                s("Enter", KEY),
                s(" for the race on a large policy set.", Style::new()),
            ]));
        }
    }
    if let Some(e) = &app.compile_err {
        lines.push(Line::from(s(e.clone(), BAD)));
    }
    f.render_widget(
        Paragraph::new(lines)
            .block(block("cedarx and cedar-policy, validated"))
            .scroll((app.scroll[5], 0)),
        area,
    );
}

// ---- the race

fn phase_color(l: &str) -> Color {
    match l {
        "schema" => Color::Rgb(90, 140, 255),
        "policies" => Color::Rgb(240, 200, 60),
        "validate" => Color::Rgb(220, 90, 200),
        "entities" => Color::Rgb(70, 200, 220),
        _ => Color::Rgb(90, 220, 110),
    }
}

/// The phase an engine is in at `t`, if it has started.
fn phase_at(ph: &[race::Phase], t: u64) -> Option<&race::Phase> {
    ph.iter().rev().find(|p| p.start_ns <= t)
}

/// The rolling rate at `t` over the window `w`, requests per second.
fn rate(samples: &[Sample], t: u64, w: u64, cedar: bool) -> f64 {
    if t == 0 {
        return 0.0;
    }
    let w = w.min(t).max(1);
    let a = race::count_at(samples, t - w, cedar);
    let b = race::count_at(samples, t, cedar);
    (b - a) as f64 / (w as f64 / 1e9)
}

fn bar_line(ph: &[race::Phase], first: u64, w_ns: u64, cursor: u64, width: usize) -> Line<'static> {
    let mut v = Vec::new();
    for i in 0..width {
        let t = (w_ns as f64 * (i as f64 + 0.5) / width as f64) as u64;
        let ch = if t > cursor {
            ("░", DIM)
        } else if let Some(p) = phase_at(ph, t) {
            let _ = first;
            ("█", Style::new().fg(phase_color(p.label)))
        } else {
            (" ", Style::new())
        };
        v.push(s(ch.0, ch.1));
    }
    Line::from(v)
}

fn draw_race(f: &mut Frame, app: &App, area: Rect) {
    match app.mode {
        RaceMode::Idle => {
            let mut lines = Vec::new();
            match &*app.prep.lock().unwrap() {
                Prep::Pending => lines.push(Line::from(s(
                    "compiling the large policy set with cedarc…",
                    KEY,
                ))),
                Prep::Failed(e) => lines.push(Line::from(s(
                    format!("could not prepare the large set: {e}"),
                    BAD,
                ))),
                Prep::Ready(p) => {
                    lines.push(Line::from(s(
                        "The large policy set",
                        Style::new().add_modifier(Modifier::BOLD),
                    )));
                    lines.push(Line::from(s(
                        format!(
                            "  {} policies ({}), {} entities, compiled by cedarc in {:.0} ms (schema {:.0} ms) to {} (.cepa) and {} (.cesc)",
                            p.policies,
                            bytes_fmt(p.policy_bytes),
                            p.entities,
                            p.compile_ms.1,
                            p.compile_ms.0,
                            bytes_fmt(p.cepa_bytes),
                            bytes_fmt(p.cesc_bytes)
                        ),
                        Style::new(),
                    )));
                    lines.push(Line::from(""));
                    lines.push(Line::from(s("Both engines start from the files, at the same instant, each on its own core:", Style::new())));
                    lines.push(Line::from(vec![s("  cedarx       ", Style::new().fg(CX).add_modifier(Modifier::BOLD)), s("loads schema.cesc, full.cepa and the entities, checked against the schema; checks each request.", Style::new())]));
                    lines.push(Line::from(vec![s("  cedar-policy ", Style::new().fg(CP).add_modifier(Modifier::BOLD)), s("parses the schema and the policies, validates them, loads the entities with the schema; validates each request.", Style::new())]));
                    lines.push(Line::from(s(
                        "Compiling is offline and not part of the race.",
                        DIM,
                    )));
                    lines.push(Line::from(""));
                    lines.push(Line::from(vec![
                        s("Press ", Style::new()),
                        s("Enter", KEY),
                        s(
                            " to start. It runs 6 s, then replays in slow motion.",
                            Style::new(),
                        ),
                    ]));
                }
            }
            if let Some(e) = &app.last_err {
                lines.push(Line::from(s(e.clone(), BAD)));
            }
            f.render_widget(
                Paragraph::new(lines)
                    .block(block("cedarx against cedar-policy on a large policy set"))
                    .wrap(Wrap { trim: false }),
                area,
            );
        }
        RaceMode::Live => draw_race_live(f, app, area),
        RaceMode::Replay => draw_race_replay(f, app, area),
    }
}

/// The live heap of an engine at `upto` ns, and its peak up to then, in bytes.
fn mem_stats(samples: &[Sample], upto: u64, cedar: bool) -> (i64, i64) {
    let k = samples.partition_point(|s| s.t_ns <= upto);
    let v = |p: &Sample| (if cedar { p.c_mem } else { p.x_mem }).max(0);
    let now = k.checked_sub(1).map_or(0, |i| v(&samples[i]));
    (now, samples[..k].iter().map(v).max().unwrap_or(0))
}

fn mem_line(now: i64, peak: i64, final_: Option<i64>) -> Line<'static> {
    let mut v = vec![
        s("heap ", DIM),
        s(mib(now as f64), Style::new().add_modifier(Modifier::BOLD)),
        s("   peak ", DIM),
        s(mib(peak as f64), Style::new().add_modifier(Modifier::BOLD)),
    ];
    if let Some(f) = final_ {
        v.push(s("   final ", DIM));
        v.push(s(mib(f as f64), Style::new().add_modifier(Modifier::BOLD)));
    }
    Line::from(v)
}

fn engine_box(
    name: &str,
    color: Color,
    rate: f64,
    total: u64,
    first: Option<u64>,
    mem: Line<'static>,
    extra: &str,
) -> Vec<Line<'static>> {
    vec![
        Line::from(vec![s(
            format!("● {name}"),
            Style::new().fg(color).add_modifier(Modifier::BOLD),
        )]),
        Line::from(vec![
            s(
                num(rate as u64),
                Style::new().fg(color).add_modifier(Modifier::BOLD),
            ),
            s(" requests/s", DIM),
        ]),
        Line::from(vec![s(num(total), Style::new()), s(" requests done", DIM)]),
        Line::from(vec![
            s("first decision ", DIM),
            s(
                first.map_or("…".to_string(), ms),
                Style::new().add_modifier(Modifier::BOLD),
            ),
        ]),
        mem,
        Line::from(s(extra.to_string(), DIM)),
    ]
}

fn draw_race_live(f: &mut Frame, app: &App, area: Rect) {
    let Some(r) = &app.race else { return };
    let t = r.elapsed_ns();
    let samples = r.samples.lock().unwrap();
    let (cx, cc) = (
        r.x.count.load(Ordering::Relaxed),
        r.c.count.load(Ordering::Relaxed),
    );
    let (rx, rc) = (
        rate(&samples, t, 250_000_000, false),
        rate(&samples, t, 250_000_000, true),
    );
    let first = |e: &race::Engine| {
        let v = e.first_ns.load(Ordering::Relaxed);
        (v != u64::MAX).then_some(v)
    };
    let ph = |e: &race::Engine| {
        e.phases
            .lock()
            .unwrap()
            .last()
            .map_or("starting", |p| p.label)
    };
    let rows = Layout::default()
        .direction(Direction::Vertical)
        .constraints([Constraint::Length(8), Constraint::Min(8)])
        .split(area);
    let top = Layout::default()
        .direction(Direction::Horizontal)
        .constraints([Constraint::Percentage(50), Constraint::Percentage(50)])
        .split(rows[0]);
    f.render_widget(
        Paragraph::new(engine_box(
            "cedarx",
            CX,
            rx,
            cx,
            first(&r.x),
            {
                let (n, p) = mem_stats(&samples, t, false);
                mem_line(n, p, None)
            },
            &format!("phase: {}", ph(&r.x)),
        ))
        .block(block("")),
        top[0],
    );
    f.render_widget(
        Paragraph::new(engine_box(
            "cedar-policy",
            CP,
            rc,
            cc,
            first(&r.c),
            {
                let (n, p) = mem_stats(&samples, t, true);
                mem_line(n, p, None)
            },
            &format!("phase: {}", ph(&r.c)),
        ))
        .block(block("")),
        top[1],
    );
    let secs = t as f64 / 1e9;
    let pts = |cedar: bool| -> Vec<(f64, f64)> { chart_points(&samples, t, cedar, false, 400) };
    let (dx, dc) = (pts(false), pts(true));
    let ymax = dx.iter().chain(dc.iter()).map(|p| p.1).fold(1.0, f64::max);
    let (mx, mc) = (
        mem_points(&samples, t, false, 400),
        mem_points(&samples, t, true, 400),
    );
    let mmax = mx.iter().chain(mc.iter()).map(|p| p.1).fold(1.0, f64::max);
    chart(
        f,
        rows[1],
        &dx,
        &dc,
        (&mx, &mc, mmax),
        secs.max(0.1),
        ymax,
        false,
        "seconds",
        &format!("live, {secs:.1} s of {:.0} s", r.secs),
    );
}

fn chart_points(
    samples: &[Sample],
    upto: u64,
    cedar: bool,
    log: bool,
    max_pts: usize,
) -> Vec<(f64, f64)> {
    series(
        samples,
        upto,
        |p| if cedar { p.c } else { p.x } as f64,
        log,
        max_pts,
    )
}

/// Live heap bytes of an engine.
fn mem_points(samples: &[Sample], upto: u64, cedar: bool, max_pts: usize) -> Vec<(f64, f64)> {
    series(
        samples,
        upto,
        |p| (if cedar { p.c_mem } else { p.x_mem }).max(0) as f64,
        false,
        max_pts,
    )
}

fn series(
    samples: &[Sample],
    upto: u64,
    val: impl Fn(&Sample) -> f64,
    log: bool,
    max_pts: usize,
) -> Vec<(f64, f64)> {
    let k = samples.partition_point(|s| s.t_ns <= upto);
    let s = &samples[..k];
    let step = (s.len() / max_pts).max(1);
    let mut v: Vec<(f64, f64)> = s
        .iter()
        .step_by(step)
        .map(|p| (p.t_ns as f64 / 1e9, val(p)))
        .collect();
    if let Some(l) = s.last() {
        v.push((l.t_ns as f64 / 1e9, val(l)));
    }
    if log {
        for p in v.iter_mut() {
            p.1 = (1.0 + p.1).log10();
        }
    }
    v
}

fn mib(b: f64) -> String {
    let m = b / 1048576.0;
    if m >= 100.0 {
        format!("{m:.0} MiB")
    } else if m >= 10.0 {
        format!("{m:.1} MiB")
    } else {
        format!("{m:.2} MiB")
    }
}

/// The chart of requests done (left axis) and of live heap bytes (right axis, drawn with dots).
/// `mem` holds the byte series of cedarx and cedar-policy and the top of the right axis.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn chart(
    f: &mut Frame,
    full: Rect,
    dx: &[(f64, f64)],
    dc: &[(f64, f64)],
    mem: (&[(f64, f64)], &[(f64, f64)], f64),
    xmax: f64,
    ymax: f64,
    log: bool,
    xunit: &str,
    title: &str,
) {
    const STRIP: u16 = 11;
    let area = Rect {
        width: full.width.saturating_sub(STRIP),
        ..full
    };
    let (xl, scale) = if xunit == "ms" {
        ("ms", 1e3)
    } else {
        ("s", 1.0)
    };
    let xs: Vec<(f64, f64)> = dx.iter().map(|p| (p.0 * scale, p.1)).collect();
    let cs: Vec<(f64, f64)> = dc.iter().map(|p| (p.0 * scale, p.1)).collect();
    let xmax = xmax * scale;
    let ytop = if log {
        ymax.ceil().max(1.0)
    } else {
        ymax * 1.05
    };
    let mmax = mem.2.max(1.0);
    // The memory series are drawn on the scale of the left axis; the right axis relabels it.
    let fit = |v: &[(f64, f64)]| -> Vec<(f64, f64)> {
        v.iter().map(|p| (p.0 * scale, p.1 / mmax * ytop)).collect()
    };
    let (xm, cm) = (fit(mem.0), fit(mem.1));
    let ds = vec![
        Dataset::default()
            .name("cedarx")
            .marker(Marker::Braille)
            .graph_type(GraphType::Line)
            .style(Style::new().fg(CX))
            .data(&xs),
        Dataset::default()
            .name("cedar-policy")
            .marker(Marker::Braille)
            .graph_type(GraphType::Line)
            .style(Style::new().fg(CP))
            .data(&cs),
        Dataset::default()
            .name("cedarx heap")
            .marker(Marker::Dot)
            .graph_type(GraphType::Line)
            .style(Style::new().fg(CX))
            .data(&xm),
        Dataset::default()
            .name("cedar-policy heap")
            .marker(Marker::Dot)
            .graph_type(GraphType::Line)
            .style(Style::new().fg(CP))
            .data(&cm),
    ];
    let ylab: Vec<TSpan> = if log {
        (0..=ytop as u32)
            .step_by(((ytop as usize) / 5).max(1))
            .map(|e| s(num(10u64.pow(e).saturating_sub(1)), DIM))
            .collect()
    } else {
        (0..=4)
            .map(|i| s(num((ytop * i as f64 / 4.0) as u64), DIM))
            .collect()
    };
    let lw = ylab.iter().map(|l| l.width()).max().unwrap_or(0) as u16;
    let xlab: Vec<TSpan> = (0..=4)
        .map(|i| s(format!("{:.1}", xmax * i as f64 / 4.0), DIM))
        .collect();
    let c = Chart::new(ds)
        .block(block(format!(
            "requests done ({}, solid, left axis) and live heap (dots, right axis), {title}",
            if log { "log scale" } else { "linear" }
        )))
        .x_axis(
            Axis::default()
                .title(TSpan::styled(xl.to_string(), DIM))
                .bounds([0.0, xmax])
                .labels(xlab),
        )
        .y_axis(Axis::default().bounds([0.0, ytop]).labels(ylab));
    f.render_widget(c, area);

    // The right axis: the labels go on the rows where the left axis has its own.
    let inner_top = area.y + 1;
    let inner_bot = area.y + area.height.saturating_sub(1);
    let mut rows: Vec<u16> = Vec::new();
    {
        let buf = f.buffer_mut();
        for y in inner_top..inner_bot.saturating_sub(1) {
            let any = (area.x + 1..area.x + 1 + lw).any(|x| buf[(x, y)].symbol().trim() != "");
            if any {
                rows.push(y);
            }
        }
    }
    if rows.len() != 5 {
        let (t, b) = (inner_top, inner_bot.saturating_sub(3));
        rows = (0..5)
            .map(|i| b - ((b - t) as f64 * i as f64 / 4.0).round() as u16)
            .collect();
    } else {
        rows.reverse();
    }
    for (i, y) in rows.iter().enumerate() {
        let v = mmax * i as f64 / 4.0;
        let r = Rect {
            x: area.x + area.width,
            y: *y,
            width: STRIP,
            height: 1,
        };
        f.render_widget(Paragraph::new(s(format!(" {}", mib(v)), DIM)), r);
    }
    let r = Rect {
        x: area.x + area.width,
        y: inner_top.saturating_sub(1),
        width: STRIP,
        height: 1,
    };
    f.render_widget(Paragraph::new(s(" heap", DIM)), r);
}

fn draw_race_replay(f: &mut Frame, app: &App, area: Rect) {
    let Some(sn) = &app.snap else { return };
    let w = app.replay.w_ns;
    let cur = app.replay.cursor_ns as u64;
    let rows = Layout::default()
        .direction(Direction::Vertical)
        .constraints([
            Constraint::Length(8),
            Constraint::Length(8),
            Constraint::Min(8),
        ])
        .split(area);
    let top = Layout::default()
        .direction(Direction::Horizontal)
        .constraints([Constraint::Percentage(50), Constraint::Percentage(50)])
        .split(rows[0]);
    let win = (w / 20).max(500_000);
    let (rx, rc) = (
        rate(&sn.samples, cur, win, false),
        rate(&sn.samples, cur, win, true),
    );
    let (cx, cc) = (
        race::count_at(&sn.samples, cur, false),
        race::count_at(&sn.samples, cur, true),
    );
    let seen = |first: u64| (first != u64::MAX && first <= cur).then_some(first);
    let avg = |total: u64, first: u64| {
        total as f64 / ((sn.end_ns.saturating_sub(first)) as f64 / 1e9).max(1e-9)
    };
    let (ax, ac) = (avg(sn.x_total, sn.x_first), avg(sn.c_total, sn.c_first));
    f.render_widget(
        Paragraph::new(engine_box(
            "cedarx",
            CX,
            rx,
            cx,
            seen(sn.x_first),
            {
                let (n, p) = mem_stats(&sn.samples, cur, false);
                mem_line(n, p, Some(mem_stats(&sn.samples, u64::MAX, false).0))
            },
            &format!("whole run: {} req/s", num(ax as u64)),
        ))
        .block(block("")),
        top[0],
    );
    f.render_widget(
        Paragraph::new(engine_box(
            "cedar-policy",
            CP,
            rc,
            cc,
            seen(sn.c_first),
            {
                let (n, p) = mem_stats(&sn.samples, cur, true);
                mem_line(n, p, Some(mem_stats(&sn.samples, u64::MAX, true).0))
            },
            &format!("whole run: {} req/s", num(ac as u64)),
        ))
        .block(block("")),
        top[1],
    );

    // The loading phases, on the time axis of the replay.
    let inner_w = rows[1].width.saturating_sub(2) as usize;
    let mut lines: Vec<Line> = Vec::new();
    lines.push(Line::from(vec![s(
        format!("{:<13}", "cedarx"),
        Style::new().fg(CX).add_modifier(Modifier::BOLD),
    )]));
    lines.push(bar_line(&sn.x_phases, sn.x_first, w, cur, inner_w));
    lines.push(phase_legend(&sn.x_phases, sn.x_first, cur));
    lines.push(Line::from(vec![s(
        format!("{:<13}", "cedar-policy"),
        Style::new().fg(CP).add_modifier(Modifier::BOLD),
    )]));
    lines.push(bar_line(&sn.c_phases, sn.c_first, w, cur, inner_w));
    lines.push(phase_legend(&sn.c_phases, sn.c_first, cur));
    let ratio_start = if sn.x_first != 0 && sn.c_first != u64::MAX {
        sn.c_first as f64 / sn.x_first as f64
    } else {
        0.0
    };
    let title = format!(
        "loading, 0 to {} (cursor {})   first decision {:.0}× sooner",
        ms(w),
        ms(cur),
        ratio_start
    );
    f.render_widget(Paragraph::new(lines).block(block(title)), rows[1]);

    let log = app.replay.log;
    let pts = |cedar: bool| chart_points(&sn.samples, cur, cedar, log, 600);
    let (dx, dc) = (pts(false), pts(true));
    let ymax = if log {
        (1.0 + sn.x_total.max(sn.c_total) as f64).log10()
    } else {
        dx.iter().chain(dc.iter()).map(|p| p.1).fold(1.0, f64::max)
    };
    let ymax = if log {
        ymax.min((1.0 + cx.max(cc).max(10) as f64).log10() + 0.5)
    } else {
        ymax
    };
    let slow = format!(
        "slow motion, {} times slower than real time{}",
        num(app.replay.slow as u64),
        if app.replay.paused { "  (paused)" } else { "" }
    );
    let (mx, mc) = (
        mem_points(&sn.samples, cur, false, 600),
        mem_points(&sn.samples, cur, true, 600),
    );
    let mmax = sn
        .samples
        .iter()
        .filter(|p| p.t_ns <= w)
        .map(|p| p.x_mem.max(p.c_mem))
        .max()
        .unwrap_or(1) as f64;
    chart(
        f,
        rows[2],
        &dx,
        &dc,
        (&mx, &mc, mmax),
        w as f64 / 1e9,
        ymax,
        log,
        "ms",
        &slow,
    );
    // The ratio of the whole run, on the last line of the chart block.
    let ratio = if ac > 0.0 { ax / ac } else { 0.0 };
    let note = Line::from(vec![
        s(
            format!(
                " whole run: cedarx {} req/s, cedar-policy {} req/s, ",
                num(ax as u64),
                num(ac as u64)
            ),
            DIM,
        ),
        s(
            format!("{ratio:.0}× the throughput"),
            Style::new().fg(CX).add_modifier(Modifier::BOLD),
        ),
    ]);
    let r = Rect {
        x: rows[2].x + 2,
        y: rows[2].y + rows[2].height.saturating_sub(1),
        width: rows[2].width.saturating_sub(4),
        height: 1,
    };
    f.render_widget(Paragraph::new(note).alignment(Alignment::Left), r);
}

fn phase_legend(ph: &[race::Phase], first: u64, cur: u64) -> Line<'static> {
    let mut v: Vec<TSpan<'static>> = Vec::new();
    for (i, p) in ph.iter().enumerate() {
        if p.label == "requests" {
            continue;
        }
        let end = ph.get(i + 1).map_or(first, |n| n.start_ns);
        let st = Style::new().fg(phase_color(p.label));
        v.push(s("█ ", st));
        v.push(s(p.label.to_string(), Style::new()));
        if end <= cur {
            v.push(s(
                format!(" {}", ms(end - p.start_ns)),
                Style::new().add_modifier(Modifier::BOLD),
            ));
        } else if p.start_ns <= cur {
            v.push(s(" …", DIM));
        }
        v.push(s("   ", Style::new()));
    }
    Line::from(v)
}

// ----------------------------------------------------------------------------------------

pub fn main(simple: &Path, large: &Path, work: &Path, cedarc: &Path) -> Res<()> {
    let mut app = App::new(simple, large, work, cedarc)?;
    let mut term = ratatui::init();
    let _ = execute!(io::stdout(), EnableMouseCapture);
    let r = (|| -> io::Result<()> {
        loop {
            app.tick();
            term.draw(|f| draw(f, &app))?;
            if event::poll(Duration::from_millis(33))? {
                match event::read()? {
                    Event::Key(k) => {
                        if k.kind == KeyEventKind::Press && !app.key(k.code, k.modifiers) {
                            return Ok(());
                        }
                    }
                    Event::Mouse(m) => match m.kind {
                        MouseEventKind::Down(MouseButton::Left) => app.click(m.column, m.row),
                        MouseEventKind::ScrollDown => app.scroll_by(3),
                        MouseEventKind::ScrollUp => app.scroll_by(-3),
                        _ => {}
                    },
                    _ => {}
                }
            }
        }
    })();
    let _ = execute!(io::stdout(), DisableMouseCapture);
    ratatui::restore();
    r.map_err(|e| e.to_string())
}
