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

/-
  Cedarc — test runner. Returns the number of failing cases as
  the process exit code (0 = all passed), mirroring cedar-lean's `UnitTest.Main`.
-/

import Tests.Examples
import Tests.ExtAndMore
import Tests.SchemaCheck
import Tests.Artifact
import Tests.Safe
import Tests.Template
import Tests.TemplateBlocks
import Tests.DecisionClasses
import Tests.DecisionFactor
import Tests.DecisionOrder
import Tests.DecisionMerge
import Tests.FullHandlers
import Tests.Normalize
import Tests.GuardedReads
import Tests.GuardBlocks
import Tests.SinglePass
import Tests.NormalizeTyped
import Tests.AtypeAll
import UnitTest.Run

open Cedarx

open UnitTest

def main : IO UInt32 := do
  TestSuite.runAll (Tests.Examples.tests ++ Tests.ExtAndMore.tests ++ Tests.SchemaCheck.tests ++
    Tests.Artifact.tests ++ Tests.Safe.tests ++ Tests.Template.tests ++
    Tests.TemplateBlocks.tests ++ Tests.DecisionClasses.tests ++ Tests.DecisionFactor.tests ++ Tests.DecisionOrder.tests ++ Tests.DecisionMerge.tests ++
    Tests.FullHandlers.tests ++ Tests.Normalize.tests ++ Tests.GuardedReads.tests ++ Tests.GuardBlocks.tests ++
    Tests.SinglePass.tests ++ Tests.NormalizeTyped.tests ++ Tests.AtypeAll.tests)
