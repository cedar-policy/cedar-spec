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

module

public import Cedar.Api
public import Cedar.Thm.Api
import all Cedar.Api.JsonInterface

/-!
# Soundness of the JSON interface

`Cedar.Api.JsonInterface.isAuthorized` reads all the inputs of an authorization from one JSON document
and evaluates them with `Cedar.Api.isAuthorized`. We prove that every successful answer is the answer
of `Cedar.Api.isAuthorized` on some inputs, so by `Cedar.Thm.isAuthorized_eq_spec` it is the answer
of the Cedar authorizer on a transitive and acyclic entity store and on policies with distinct ids.
-/

namespace Cedar.Thm.JsonInterface

open Cedar.Api

/-- **Soundness of the JSON interface.** If `Cedar.Api.JsonInterface.isAuthorized` returns the
response `r` on the text `s`, then there are a request `req`, a policy set `ps` and an entity store
`es` such that `r` is `Cedar.Api.isAuthorized req ps es`. By `Cedar.Thm.isAuthorized_eq_spec`, `r` is then the
response of the Cedar authorizer on closed entities and on policies with distinct ids. -/
public theorem isAuthorized_sound (s : String) (r : Response) :
  Api.JsonInterface.isAuthorized s = .ok r →
  ∃ (req : Request) (ps : PolicySet) (es : Entities), r = Api.isAuthorized req ps es
:= by
  intro h
  unfold Api.JsonInterface.isAuthorized at h
  cases hc : Cedar.Frontend.Json.parseIsAuthorizedInput s with
  | error e => simp [hc, bind, Except.bind] at h
  | ok c =>
    cases ht : Api.JsonInterface.toApi c with
    | error e => simp [hc, ht, bind, Except.bind] at h
    | ok t =>
      have ⟨req, ps, es⟩ := t
      simp only [hc, ht, bind, Except.bind, Except.ok.injEq] at h
      exact ⟨req, ps, es, h.symm⟩

end Cedar.Thm.JsonInterface
