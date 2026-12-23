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

import UnitTest.BatchedEvaluator
import UnitTest.CedarProto
import UnitTest.Datetime
import UnitTest.Decimal
import UnitTest.IPAddr
import UnitTest.JsonRequest
import UnitTest.JsonEntities
import UnitTest.JsonIsAuthorized
import UnitTest.ApiFromJson
import UnitTest.EntityText
import UnitTest.SchemaText
import UnitTest.Linker
import UnitTest.PartialSchema
import UnitTest.PolicyParser
import UnitTest.Proto
import UnitTest.Wildcard
import UnitTest.TPE
import UnitTest.Levels

open UnitTest

def tests :=
  [BatchedEvaluator.tests] ++
  Datetime.tests ++
  Decimal.tests ++
  IPAddr.tests ++
  JsonRequest.tests ++
  JsonEntities.tests ++
  JsonIsAuthorized.tests ++
  ApiFromJson.tests ++
  EntityText.tests ++
  SchemaText.tests ++
  Linker.tests ++
  PartialSchema.tests ++
  PolicyParser.tests ++
  Wildcard.tests ++
  Proto.tests ++
  CedarProto.tests ++
  TPE.tests ++
  Levels.tests

def main : IO UInt32 := do
  TestSuite.runAll tests
