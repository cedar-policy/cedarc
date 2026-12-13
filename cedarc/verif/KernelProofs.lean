/-
 Copyright Cedar Contributors

 Licensed under the Apache License, Version 2.0 (the "License");
 you may not use this file except in compliance with the License.
 You may obtain a copy of the License at

      https://www.apache.org/licenses/LICENSE-2.0

 Unless required by applicable law or agreed to in writing, software
 distributed under the License is distributed on an "AS IS" BASIS,
 WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 See the License for the specific language governing permissions and
 limitations under the License.
-/

import Kernel
import KernelProofs.Basic
import KernelProofs.Rel
import KernelProofs.Loops
import KernelProofs.Clone
import KernelProofs.Eq
import KernelProofs.Types
import KernelProofs.Lub
import KernelProofs.Lists
import KernelProofs.Lookup
import KernelProofs.Comb
import KernelProofs.Walk
import KernelProofs.Order
import KernelProofs.Canon
import KernelProofs.Subst
import KernelProofs.CombUnary
import KernelProofs.CombBinary
import KernelProofs.CombAttr
import KernelProofs.CombSet
import KernelProofs.CombCall
import KernelProofs.AtypeAll
import KernelProofs.Validate
import KernelProofs.WellFormed
import KernelProofs.Typing
import KernelProofs.Bytecode
import KernelProofs.Sort
import KernelProofs.CompilerBasic
import KernelProofs.Compiler
import KernelProofs.Arena
import KernelProofs.Assemble
import KernelProofs.Load
import KernelProofs.Authorizer
import KernelProofs.Wire
import KernelProofs.Restrict
import KernelProofs.Normalize
import KernelProofs.NormalizeM
import KernelProofs.ActionHolds
import KernelProofs.IR
import KernelProofs.Simplify
import KernelProofs.Tree
import KernelProofs.Schedule
import KernelProofs.Structure
import KernelProofs.Cost
import KernelProofs.FullPath
import KernelProofs.DecisionPath
import KernelProofs.Rewrite
import KernelProofs.Steps
import KernelProofs.Pipeline
import KernelProofs.TInput
import KernelProofs.Template
import KernelProofs.Templates
import KernelProofs.WireLinks
import KernelProofs.ArtifactH
import KernelProofs.Read
import KernelProofs.SchemaDecode
import KernelProofs.Relink
import KernelProofs.RelinkCheck
import KernelProofs.SchemaIntern
import KernelProofs.SchemaCompile
import KernelProofs.SchemaWrite
import KernelProofs.SchemaDecompile
import KernelProofs.EndToEnd
import KernelProofs.Axioms
