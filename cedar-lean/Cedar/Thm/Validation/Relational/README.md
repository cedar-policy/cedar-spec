# Proofs about the relational specification

These files prove that each relation in `Cedar/Validation/Relational` holds exactly when the
validator function it describes succeeds. The typing theorems assume `EnvAssumptions` of the
environment, and the validation theorems assume it of each of the schema's request environments.
Their `_of_validateWellFormed` versions assume instead that `validateWellFormed` succeeds.

| Theorem | File | How it is proved |
|---|---|---|
| `hasType_iff_typeOf_ok` | `Completeness.lean` | Soundness (`hasType_sound`, `Soundness.lean`) is by induction on the derivation, each rule matching the branch of `typeOf` it describes. Completeness (`typeOf_complete`) is by functional induction on `typeOf`, building the rule for each branch. The two sides' capabilities agree only up to set equality, which `hasType_capsCongr` (`CapsCongr.lean`) handles. |
| `hasType_strict_iff_typeOf_ok` | `Completeness.lean` | A `HasType true true` derivation weakens to a `HasType false false` one and meets `EntitiesDeclared` and `ParserImage` (`Flags.lean`); conversely a `typeOf` run on an expression meeting both is a strict derivation. |
| `validate_iff` | `Policy.lean` | The typing theorem in each request environment (`typedInEnvs_iff`), together with `checkEntities` agreeing with `EntitiesDeclared`, gives the result for one policy; the policy set follows. |
| `validateWithLevel_iff` | `Level.lean` | `LevelOk` and `EntityAccessOk` follow `checkLevel` and `checkEntityAccessLevel` case by case, reading the types they need from `HasType` premises; the rest is as for `validate_iff`. |
| `validateRequest_iff` | `Request.lean` | Each `InstanceOf…` relation agrees with its Boolean check, by induction on the value and type; a request is valid when it matches one environment. |
| `validateEntities_iff` | `Entities.lean` | Each entity's instance relations agree with their checks, and the store follows entity by entity. |
| `typeEnvWF_iff_validateWellFormed` | `EnvironmentValidation.lean` | Each well-formedness relation agrees with its part of `TypeEnv.WellFormed`, which Cedar already proves equivalent to `validateWellFormed`. |
| `envAssumptions_of_validateWellFormed` | `Policy.lean` | From `TypeEnv.WellFormed.envAssumptions` (`WellFormed.lean`): sorted keys are distinct, and well-formed types satisfy `TyWf` and `TypeValid`. |
