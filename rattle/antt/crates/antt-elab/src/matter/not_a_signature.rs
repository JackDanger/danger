// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `NotASignature`: a `data` declaration is not in the grammar of signatures (docs/kernel/signatures.md), or a face of a constructor's boundary is not in the closed grammar of
//! faces (docs/kernel/hits.md, "Faces").

use super::clauses::NotExplicit;
use super::nested_recursion::Declared;
use super::{NamedItem, Quoted, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in NotASignature {
    /// A binder of a recursive field's type, `(ȳ : B̄) → X ē`, is not explicit.
    BinderOfARecursiveFieldNotExplicit = "binder-of-a-recursive-field-not-explicit" {
        binder: Option<NamedItem>,
        written: NotExplicit,
    },
    /// After a constructor's dimensions stands a cubical subtype in brackets, `(i : 𝕀) → (X … [ … ])`, where the target and the boundary stand bare.
    BoundaryInParentheses = "boundary-in-parentheses" {
        /// the dimensions before it, those that have names
        dimensions: Vec<NamedItem>,
    },
    /// A `coe` stands in a face at a position whose type has indices.
    CoeInAFace = "coe-in-a-face",
    /// The line of an `fcoe` in a face is headed by something other than a type being declared.
    CoeAlongAnotherType = "coe-in-a-face-along-another-type" {
        declared: Declared,
        /// the type of the position that the `fcoe` stands at
        position: NamedItem,
    },
    /// The line of an `fcoe` in a face lies in another type of the `mutual` block than the position that the `fcoe` stands at.
    CoeLeavesItsSort = "coe-in-a-face-leaves-its-sort" { position: NamedItem, line_in: NamedItem },
    /// A `coe`, an `fcoe` or a `tcoe` stands in a face at a position whose type has no indices.
    CoeWithoutIndices = "coe-in-a-face-without-indices" { position: NamedItem },
    /// A `com` stands in a face.
    ComInAFace = "com-in-a-face" {
        /// the type of the position that it stands at
        position: NamedItem,
        /// how many indices that type has
        indices: usize,
    },
    /// An `hcom` or an `fcoe` in a face is applied to arguments.
    CompositionAppliedInAFace = "composition-applied-in-a-face" {
        /// it is an `fcoe`; else an `hcom`
        coercion: bool,
        arguments: usize,
    },
    /// In a face, at an infinitary field `(ȳ : B̄) → X ē` of an earlier constructor, a composition stands under fewer λ binders than the field has arguments.
    CompositionShortOfTheArgumentsOfAField = "composition-short-of-the-arguments-of-a-field" {
        constructor: NamedItem,
        /// which of the constructor's fields, from 1
        nth_field: usize,
        /// how many arguments the field has
        arguments: usize,
        /// how many of them the λs bind
        bound: usize,
    },
    /// A point constructor's type does not end in the type that it is declared under.
    DoesNotEndInItsType = "constructor-does-not-end-in-its-type" {
        declared: NamedItem,
        /// what it ends in holds a type being declared, under another head
        mentions_a_declared_type: bool,
    },
    /// A constructor's type ends in a definition applied, which is no path-type definition as `◌≡◌` and `Path` are.
    EndsInADefinition = "constructor-ends-in-a-definition" {
        definition: NamedItem,
        /// the type that the constructor is declared under
        declared: NamedItem,
        why: NoPathType,
    },
    /// A constructor's type ends in a section of an operator, `(x ≡◌)`.
    EndsInASection = "constructor-ends-in-a-section" {
        operator: NamedItem,
        /// the type that the constructor is declared under
        declared: NamedItem,
    },
    /// A constructor's type ends in another type of the `mutual` block than the one that it is declared under.
    EndsInASibling = "constructor-ends-in-a-sibling" { declared_under: NamedItem, ends_in: NamedItem },
    /// A constructor's type ends in an item applied that antt does not take for a definition.
    EndsInAnotherItem = "constructor-ends-in-another-item" {
        head: NamedItem,
        head_is: Item,
        /// the type that the constructor is declared under
        declared: NamedItem,
    },
    /// A face is headed by a constructor of an admitted data type.
    ConstructorOfAnotherTypeInAFace = "constructor-of-another-type-in-a-face" {
        /// as the author wrote it; `whole()` where the name has one candidate
        constructor: NamedItem,
        /// the constructors that the name may mean, each by the kernel's name, which does not say its type
        candidates: Vec<NamedItem>,
        declared: Declared,
    },
    /// A face is headed by a definition.
    DefinitionInAFace = "definition-in-a-face" { definition: NamedItem, declared: Declared },
    /// In a constructor's type a binder at or after the first dimension is not explicit.
    DimensionNotExplicit = "dimension-not-explicit" {
        binder: Option<NamedItem>,
        written: NotExplicit,
        /// its type is `𝕀`; else it is a field that follows a dimension
        is_a_dimension: bool,
    },
    /// A constructor's dimension has no name: `𝕀 → …`. The error's place is what follows it.
    DimensionNotNamed = "dimension-not-named" { dimension_at: crate::span::Span },
    /// A constructor's dimensions stand in two telescopes: `(i : 𝕀) → (j : 𝕀) → X … [ … ]`.
    DimensionsInSeveralTelescopes = "dimensions-in-several-telescopes" {
        /// those of the first telescope that have names
        outer: Vec<NamedItem>,
        /// those that stand before the boundary
        inner: Vec<NamedItem>,
    },
    /// After a constructor's dimensions stands no boundary: `(i : 𝕀) → X`.
    DimensionsWithoutABoundary = "dimensions-without-a-boundary" {
        /// those that have names
        dimensions: Vec<NamedItem>,
    },
    /// A path constructor is written `x ≡ y`, with its family left implicit, and the type that it is declared under has indices.
    FamilyLeftImplicit = "family-of-a-path-constructor-left-implicit" {
        declared: NamedItem,
        /// how many indices it has
        indices: usize,
    },
    /// In a constructor's type a dimension is followed by a field, `(i : 𝕀) (x : A) → …`, or by anything else in an arrow of its own, `(i : 𝕀) → A → …`, `(i : 𝕀) → (j : 𝕀) → X`. The error's
    /// place is what follows.
    FieldAfterADimension = "field-after-a-dimension" {
        /// the first dimension that stands too early, by its name; none: it has no name
        dimension: Option<NamedItem>,
        dimension_at: crate::span::Span,
    },
    /// A field's type ends in `written`, which holds a type being declared and is headed by nothing that a type can be headed by: `node : (T , T) → T`.
    NotAFieldsForm = "field-not-of-the-form" { declared: Declared, written: Quoted },
    /// A hole stands for a face.
    HoleInAFace = "hole-in-a-face",
    /// A `data` declaration of a `mutual` block mentions a function of the block, and that function leads back to the declaration through what it mentions. The error's place is the mention.
    InductionRecursion = "induction-recursion" {
        data: Box<NamedItem>,
        /// the function that it mentions, at the error's place
        function: Box<NamedItem>,
        /// the members of the block on the shortest way from the function back to the declaration, between the two
        through: Vec<NamedItem>,
        /// The last on that way mentions the declaration by a constructor of it, and not by its own name.
        closed_by: Option<Box<ClosedByAConstructor>>,
    },
    /// A λ stands in a face where no infinitary field of an earlier constructor is.
    LambdaInAFace = "lambda-in-a-face",
    /// A face is none of the forms of the grammar of faces, and none of those that have a finding of their own.
    NotInTheGrammarOfFaces = "not-in-the-grammar-of-faces" { declared: Declared },
    /// A parameter of a target `X p̄ ē` is written as something other than the declaration's own variable at that position.
    ParameterOfATargetNotUniform = "parameter-of-a-target-not-uniform" {
        /// which of the declaration's parameters, from 1, those of the enclosing `mod _` blocks counted
        nth: usize,
    },
    /// A path constructor is a path in something other than the type that it is declared under.
    PathInAnotherType = "path-constructor-in-another-type" {
        declared: NamedItem,
        /// what it is a path in holds a type being declared, under another head
        mentions_a_declared_type: bool,
    },
    /// In a constructor's boundary a recursive field of the constructor stands inside an external argument.
    RecursiveFieldInAnExternalArgument = "recursive-field-in-an-external-argument",
    /// A target `X p̄ ē`, at the end of a constructor's type or of a recursive field's, or in the line of an `fcoe` in a face, has other arguments than the declaration gives `X`.
    TargetNotAsDeclared = "target-not-as-declared" {
        sort: NamedItem,
        /// how many explicit indices the sort has
        indices: usize,
        fault: TargetsFault,
    },
    /// A target `X p̄ ē` is given level arguments. The error's place is the application to them.
    TargetTakesNoLevels = "target-takes-no-levels" { sort: NamedItem },
    /// A `tcoe` stands in a face at a position whose type has indices.
    TcoeInAFace = "tcoe-in-a-face",
}
}

shaped! {
/// How the way back to a `data` declaration closes, where it is not by the declaration's own name.
pub struct ClosedByAConstructor {
    /// the member of the block that names the constructor: the last on the way, or the function itself
    pub named_by: NamedItem,
    pub constructor: NamedItem,
}
}

shaped! {
/// What an item is that antt does not take for a definition.
pub enum Item {
    /// a data type
    DataType,
    /// a constructor
    Constructor,
    /// a declared record
    Record,
    /// the projection function of a record's field
    Projection,
    /// a `ruleset`
    Ruleset,
    /// a tactic
    Tactic,
    /// a definition of a cached module that is not loaded yet. (The run that meets one counts for nothing, and is made again with the module loaded: no caller is known to see this.)
    NotLoaded,
}
}

shaped! {
/// Why a definition is no path-type definition, one that unfolds to `(i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]` over exactly its family `A` and its endpoints `x` and `y`: the first thing
/// that antt finds in the way (`Elab::path_shape`).
pub enum NoPathType {
    /// it, or a definition that it unfolds to, is sealed: antt looks through no sealed definition here, whatever stands behind it
    Sealed,
    /// it, or a definition that it unfolds to, has no body to read: an axiom, say, or a declaration with holes that stands by its signature
    NotRead,
    /// it has not come to a head after the 256 steps that antt takes here
    TooManySteps,
    /// it unfolds to an application that computes no further
    StuckApplication,
    /// it unfolds to something other than an extension type
    NotAnExtensionType,
    /// the extension type has several dimensions
    SeveralDimensions,
    /// the extension type's faces are not `i = 0` and `i = 1`, one of each
    NotTheTwoEndpoints,
    /// the line of the extension type is not one of the definition's arguments by itself: it is computed
    FamilyComputed,
    /// what stands on a face is not one of the definition's arguments by itself
    EndpointComputed,
    /// the definition takes an argument that is neither the family nor an endpoint
    FurtherArguments,
    /// an endpoint is not declared in the family, `(x : A)`
    EndpointNotInTheFamily,
    /// the family is not declared as `(A : Type ℓ)`
    FamilyNotAType,
    /// the family's universe is compound, `Type (ℓ + 1)`, or the definition has a level parameter of its own beside the family's
    OtherLevels,
}
}

shaped! {
/// In what a target's arguments differ from the declaration.
pub enum TargetsFault {
    /// An explicit parameter is not written in its turn: nothing is left, or an argument given by a name stands there.
    Parameter {
        /// which of the declaration's parameters, from 1, those of the enclosing `mod _` blocks counted
        nth: usize,
    },
    /// What stands after the parameters is not one plain term for each explicit index, with implicit ones by name among them.
    Indices {
        /// how many arguments stand there
        given: usize,
        /// one of them is given by a name
        named: bool,
    },
}
}

fn ticked(to: &mut Wording, item: &NamedItem) {
    to.words("`").name(item).words("`");
}

const WRITE_FCOE: &str = "to carry a boundary term between indices of the family being declared, write `fcoe r s (z. X p̄ ē) m`";

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::BinderOfARecursiveFieldNotExplicit { .. } => {
                to.words("a recursive field's argument binders are explicit `(y : B)`");
            }
            Finding::BoundaryInParentheses { .. } => {
                to.words("a constructor's boundary system follows its target directly, `… (i : 𝕀) → X … [ … ]`: parenthesized, `(X … [ … ])` is the cubical subtype (a pretype), not a constructor's target and boundary");
            }
            Finding::CoeInAFace => {
                to.words(
                    "`coe` is not among the forms of a face (antt's docs/kernel/hits.md \"Faces\")",
                )
                .advice()
                .words(WRITE_FCOE);
            }
            Finding::CoeAlongAnotherType { declared, .. } => {
                to.words("the line of an `fcoe` in a face must be ")
                    .clause(declared)
                    .words(" itself at the declaration's own parameters and some indices, `(z. X p̄ ē)` — a face is carried between indices of the family being declared, never along another type (antt's docs/kernel/hits.md \"Faces\")");
            }
            Finding::CoeLeavesItsSort { position, .. } => {
                to.words("the line of an `fcoe` in a face stays within the sort of the position it stands at, ");
                ticked(to, position);
                to.words(": it moves a boundary term between that sort's indices");
            }
            Finding::CoeWithoutIndices { position } => {
                to.words("a coercion in a face carries a boundary term between INDICES of the position's sort (`fcoe r s (z. X p̄ ē) m`), and ");
                ticked(to, position);
                to.words(" has no indices; within one type a face needs no coercion")
                    .advice()
                    .words("write the boundary term itself, or an `hcom` of boundary terms");
            }
            Finding::ComInAFace { position, indices } => {
                to.words("a `com` in a face is written through the grammar's own forms (antt's docs/kernel/hits.md \"Faces\"): ");
                match indices {
                    0 => {
                        ticked(to, position);
                        to.words(" has no indices, so a face's type never varies and a composite there is just `hcom r s M [ ψ ↦ j. N | … ]`");
                    }
                    _ => {
                        to.words("at a position of fixed index it is just `hcom r s M [ ψ ↦ j. N | … ]`; along a line in ");
                        ticked(to, position);
                        to.words("'s indices it is the composition of coerced terms, `hcom r s (fcoe r s (z. ")
                            .name(position)
                            .words(" p̄ ē) M) [ ψ ↦ j. fcoe j s (z. ")
                            .name(position)
                            .words(" p̄ ē) N | … ]`");
                    }
                }
            }
            Finding::CompositionAppliedInAFace { .. } => {
                to.words("in a face, a composition or coercion stands by itself — it is not applied to arguments");
            }
            Finding::CompositionShortOfTheArgumentsOfAField {
                constructor,
                nth_field,
                arguments,
                ..
            } => {
                to.words("in this face, a composition at ");
                ticked(to, constructor);
                to.words("'s infinitary field ")
                    .number(*nth_field as u64)
                    .words(" goes under a λ binding all its ")
                    .number(*arguments as u64)
                    .words(" argument(s) — `λ ȳ. hcom … (f ȳ) [ … ]` — since its type is the field's instance at those arguments");
            }
            Finding::DoesNotEndInItsType { declared, .. } => {
                to.words("this constructor is declared under `data ")
                    .name(declared)
                    .words("`, so its type must end in `")
                    .name(declared)
                    .words(" …`, and this one's does not")
                    .advice()
                    .words("put what the constructor takes first and `")
                    .name(declared)
                    .words(" …` last, as in `c : A → ")
                    .name(declared)
                    .words(" …`");
            }
            Finding::EndsInADefinition {
                definition,
                declared,
                ..
            } => {
                to.words("this constructor's type ends in an application of ");
                ticked(to, definition);
                to.words(", which is neither the target `")
                    .name(declared)
                    .words(" …` nor a path-type definition — one over exactly a family `(A : Type ℓ)` and two endpoints `(x y : A)`, or one point `(x : A)` for both ends, with at most one level parameter, that unfolds to `(i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]`, as `◌≡◌` and `Path` are (`x ≡ y`, `Path A x y`; a family COMPUTED from the arguments, as `PathP (λ _. ")
                    .name(declared)
                    .words(") x y`, a head with further parameters, or one whose family sits at a compound universe `Type (ℓ + 1)` is not recognized)")
                    .advice()
                    .words("write the extension type `(i : 𝕀) → ")
                    .name(declared)
                    .words(" … [ i = 0 ↦ x | i = 1 ↦ y ]`; or, if the constructor was meant to make ");
                ticked(to, declared);
                to.words(" a proposition, write `(x y : ")
                    .name(declared)
                    .words(" …) → x ≡ y`; to make it a set, use a hub and spokes: antt's docs/primer-cubes.md, \"Set truncation and set quotients\"");
            }
            Finding::EndsInASection { operator, declared } => {
                to.words("this constructor's type ends in an operator section of ");
                ticked(to, operator);
                to.words(", which is a function, not a type")
                    .advice()
                    .words("end it in the target `")
                    .name(declared)
                    .words(" …` or a path type `x ≡ y` / `Path A x y`");
            }
            Finding::EndsInASibling {
                declared_under,
                ends_in,
            } => {
                to.words("this constructor is declared under `data ")
                    .name(declared_under)
                    .words("` but its type ends in `")
                    .name(ends_in)
                    .words(" …`, a sibling sort of the `mutual` block: a constructor constructs the sort it is declared under")
                    .advice()
                    .words("move it under `data ")
                    .name(ends_in)
                    .words("`, or make its target `")
                    .name(declared_under)
                    .words(" …` (a sibling sort may be the target of its recursive FIELDS)");
            }
            Finding::EndsInAnotherItem { head, declared, .. } => {
                to.words("this constructor's type ends in `")
                    .name(head)
                    .words(" …`; a constructor of ");
                ticked(to, declared);
                to.words(" must end in its target `")
                    .name(declared)
                    .words(" …` (or, for a path constructor, `x ≡ y` / `Path (")
                    .name(declared)
                    .words(" …) x y` / `(i : 𝕀) → ")
                    .name(declared)
                    .words(" … [ … ]`)");
            }
            Finding::ConstructorOfAnotherTypeInAFace {
                constructor,
                declared,
                ..
            } => {
                ticked(to, constructor);
                to.words(" is a constructor of another data type, not of ")
                    .clause(declared)
                    .words(": a face may use only THIS declaration's earlier constructors (applied to their fields and dimensions) and the constructor's own recursive fields");
            }
            Finding::DefinitionInAFace {
                definition,
                declared,
            } => {
                ticked(to, definition);
                to.words(" is a definition, and a face of a constructor's boundary is not an arbitrary term: it is a term of the closed boundary grammar (antt's docs/kernel/hits.md \"Faces\") — this constructor's recursive fields, EARLIER constructors of ")
                    .clause(declared)
                    .words(" applied to their fields and dimensions, `λ` over an external argument, and `hcom r s … [ψ ↦ j. … | …]` of such terms (between indices, `fcoe r s (z. X p̄ ē) …`). A face cannot go through a definition; if ");
                ticked(to, definition);
                to.words(" stands for a composite of paths here, write that composite out: a reversed path `sym p` at dimension i is `hcom 0 1 (p 0) [ i = 0 ↦ j. p j | i = 1 ↦ j. p 0 ]`, a concatenation `p ∙ q` at i is `hcom 0 1 (p i) [ i = 0 ↦ j. p 0 | i = 1 ↦ j. q j ]` (with `p 0` itself written as a boundary term — the earlier constructor it is a face of, or `p 0` when `p` is an earlier path constructor)");
            }
            Finding::DimensionNotExplicit { .. } => {
                to.words("a constructor's dimension is an explicit binder `(i : 𝕀)`");
            }
            Finding::DimensionNotNamed { .. } => {
                to.words("a constructor's dimension is a NAMED binder, `(i : 𝕀) →`, followed by the target and its boundary system `X … [ … ]`");
            }
            Finding::DimensionsInSeveralTelescopes { .. } => {
                to.words("a constructor's dimensions go in ONE telescope before its boundary: `… (i j : 𝕀) → X … [ … ]`, not `(i : 𝕀) → (j : 𝕀) → …`");
            }
            Finding::DimensionsWithoutABoundary { .. } => {
                to.words("a constructor with dimensions ends in its boundary system over them: `… (i : 𝕀) → X … [ i = 0 ↦ … | i = 1 ↦ … ]` — any faces over its own dimensions, `[ ]` for none (a constructor's target is never the bare line `(i : 𝕀) → X`)");
            }
            Finding::FamilyLeftImplicit { declared, .. } => {
                to.words("this path constructor's type leaves its family implicit, but ");
                ticked(to, declared);
                to.words(" is an indexed family, so the target's indices are written nowhere")
                    .advice()
                    .words("write the family, `Path (")
                    .name(declared)
                    .words(" p̄ ē) x y`, or the extension type `(i : 𝕀) → ")
                    .name(declared)
                    .words(" p̄ ē [ i = 0 ↦ x | i = 1 ↦ y ]`");
            }
            Finding::FieldAfterADimension { .. } => {
                to.words("a constructor's dimension `(i : 𝕀)` comes after ALL its fields");
            }
            Finding::NotAFieldsForm { declared, written } => {
                to.clause(declared)
                    .words(" may occur in a constructor's type only at the end of a field's type, as `X …` or `B → X …` with `X` the type, and `")
                    .quoted(written)
                    .words("` is not of that form");
            }
            Finding::HoleInAFace => {
                to.words("a hole cannot stand for a face of a constructor's boundary (the boundary is part of the type's definition, checked when the declaration is installed)")
                    .advice()
                    .words("write the face, or leave the constructor out until it is known");
            }
            Finding::InductionRecursion {
                data,
                function,
                through,
                closed_by,
            } => {
                let ticked = |to: &mut Wording, item: &NamedItem| {
                    to.words("`").name(item).words("`");
                };
                to.words("the data declaration ");
                ticked(to, data);
                to.words(" mentions ");
                ticked(to, function);
                to.words(", a function of the same `mutual` block, and ");
                ticked(to, function);
                to.words(" leads back to ");
                ticked(to, data);
                if !through.is_empty() {
                    to.words(" through ").list(through, ", ", ticked);
                }
                if let Some(closed_by) = closed_by {
                    to.words(", ");
                    ticked(to, &closed_by.named_by);
                    to.words(" naming ");
                    ticked(to, &closed_by.constructor);
                    to.words(" — inside this block ");
                    ticked(to, data);
                    to.words("'s constructor, whatever else bears the name");
                }
                to.words(": a data type and a function each defined through the other — induction-recursion — which the kernel's theory of signatures does not admit (antt's docs/kernel/signatures.md R5)");
            }
            Finding::LambdaInAFace => {
                to.words("a λ is read in a face only at an INFINITARY recursive position of an earlier constructor (a field `(ȳ : B̄) → X ē`), binding at most that field's arguments; a face itself, or an ordinary recursive position, takes no λ");
            }
            Finding::NotInTheGrammarOfFaces { declared } => {
                to.words("a face of a path constructor's boundary is a term of the closed boundary grammar (antt's docs/kernel/hits.md \"Faces\"): a recursive field of the constructor (possibly applied), an earlier constructor of ")
                    .clause(declared)
                    .words(" applied to its fields (and its dimensions, if it has any), `λ` over an external argument around such a term, an `hcom r s … [ ψ ↦ j. … | … ]` whose cap and tubes are such terms, or — between indices — `fcoe r s (z. X p̄ ē) …` around one; not an arbitrary term");
            }
            Finding::ParameterOfATargetNotUniform { .. } => {
                to.words("the parameters of a constructor's target must be the declaration's parameter variables, in order (uniform parameters); what varies between constructors is an INDEX, declared after the colon");
            }
            Finding::PathInAnotherType { declared, .. } => {
                to.words("this path constructor is declared under `data ")
                    .name(declared)
                    .words("`, so it must be a path in `")
                    .name(declared)
                    .words(" …`, and this one is a path in something else")
                    .advice()
                    .words("write `x ≡ y` with `x`, `y` in `")
                    .name(declared)
                    .words(" …`, `Path (")
                    .name(declared)
                    .words(" …) x y`, or `(i : 𝕀) → ")
                    .name(declared)
                    .words(" … [ … ]`");
            }
            Finding::RecursiveFieldInAnExternalArgument => {
                to.words("this is a recursive field of the constructor being declared: in its boundary it may stand only as a face itself or at a recursive position of an earlier constructor — not inside an external argument (antt's docs/kernel/signatures.md R2, the closed boundary grammar)");
            }
            Finding::TargetNotAsDeclared { sort, indices, .. } => {
                to.words("a constructor's (or recursive field's) target must be ");
                ticked(to, sort);
                to.words(" applied to its parameters exactly as declared and then to ")
                    .number(*indices as u64)
                    .words(" index term(s); an implicit parameter or index is left out, or given by its name in its place");
            }
            Finding::TargetTakesNoLevels { sort } => {
                to.words("the target `")
                    .name(sort)
                    .words(" …` takes no level arguments: inside its declaration ");
                ticked(to, sort);
                to.words(" is always at the declaration's own levels, so write it applied to its parameters and indices only");
            }
            Finding::TcoeInAFace => {
                to.words("`tcoe` is not among the forms of a face (antt's docs/kernel/hits.md \"Faces\"): a face stays at the declaration's own parameters")
                    .advice()
                    .words(WRITE_FCOE);
            }
        }
    }
}
