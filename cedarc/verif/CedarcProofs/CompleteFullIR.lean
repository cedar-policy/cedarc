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
import CedarcProofs.CompleteFullTree
import CedarcProofs.CompleteDecisionIndexTree

/-!
# Measures of the tree engine

The measures of `tree.index`, `tree.index_tree`, `tree.lower_tree` and `tree.split_tree` in the
measure `IRMeas` of the full path.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass

namespace CedarcProofs
open cedarc_kernel CF

/-- The position of the last item that `tree.index k ps` builds: `k + ps.length - 1`. -/
def indexMeas (k : Nat) (ps : List (Policy × Merged.MTypedExpr)) : Nat := k + ps.length - 1

/-- `index_tree` has no limit of its own: the measure is `0`. -/
def indexTreeMeas (_envs : List TypeEnv) (_vs : List Var) (_l : List Pass.Item) : Nat := 0

/-- `lower_tree` has no limit of its own: the measure is `0`. -/
def lowerTreeMeas (_t : Pass.Tree Pass.Item) : Nat := 0

/-- `split_tree` has no limit of its own: the measure is `0`. -/
def splitTreeMeas (_refine : List Bool → List TypeEnv → Pass.Item → Option Pass.Item) (_vs : List Var)
    (_envs : List TypeEnv) (_l : List Pass.Item) : Nat := 0

end CedarcProofs
