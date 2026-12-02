# Relational specification of the validator

The files in this folder state Cedar's validator as inductive relations: one rule per case of the
function each relation describes. `Cedar/Thm/Validation/Relational` proves that each relation holds
exactly when its function succeeds. Nothing outside these two folders changes, apart from one import.

| Relation | File | Describes | Theorem | Proved in |
|---|---|---|---|---|
| `HasType` | `Typing.lean` | `typeOf` | `hasType_iff_typeOf_ok` | `Soundness`, `Completeness`, `CapsCongr` |
| `HasType true true` | `Typing.lean` | `typeOf` plus the parser's and `validate`'s syntactic checks | `hasType_strict_iff_typeOf_ok` | `Flags`, `Completeness` |
| `ValidPolicy` | `Policy.lean` | `validate` | `validate_iff` | `Policy` |
| `ValidPolicyAtLevel` | `Level.lean` | `validateWithLevel` | `validateWithLevel_iff` | `Level` |
| `ValidRequest` | `Request.lean` | `validateRequest` | `validateRequest_iff` | `Request` |
| `ValidEntities` | `Entities.lean` | `validateEntities` | `validateEntities_iff` | `Entities` |
| `TypeEnvWF` | `WellFormed.lean` | `TypeEnv.validateWellFormed` | `typeEnvWF_iff_validateWellFormed` | `EnvironmentValidation` |

The typing theorems assume `EnvAssumptions` (`Assumptions.lean`): distinct keys in the entity and
action schemas, and well-formed, declared types in the schema and the request type. Every environment
`validateWellFormed` accepts satisfies it (`envAssumptions_of_validateWellFormed`), so the
`_of_validateWellFormed` versions of the theorems hold for every schema Cedar accepts, with no
further hypothesis.

`Cedar/Thm/Validation/Relational/README.md` says how each theorem is proved.

## Reading it

1. The module doc of `Typing.lean` and its *Strictness flags* section, which explains the flags
   `decl` and `syn`.
2. `HasType` next to `typeOf` (`Cedar/Validation/Typechecker.lean`). Each rule is named after the
   expression form and the case it types (`litInt`, `binaryAppLessInt`, `hasAttrRecordNotFound`, ...),
   and corresponds to one branch of `typeOf` or of the helper it calls for that form.
3. `Assumptions.lean`, then the other relations. Each is short and mirrors one validator function.
4. The statements of the theorems in the table. The proofs are long but mechanical: Lean checks
   them, and they use only the standard axioms.

The theorems already guarantee that each relation matches its function, so a review is about
whether the relations read as a specification: whether the rules are clear and named after the
code they mirror, and whether `EnvAssumptions` asks for nothing a real schema lacks.
