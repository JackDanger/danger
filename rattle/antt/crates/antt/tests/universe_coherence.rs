// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Property test: face-restriction coherence of coe/hcom at V types and at formal composite
//! types (hcom at a universe), generated through the text front door.
//!
//! A generator produced tens of thousands of configurations
//! of these Kan operations over NEUTRAL data and checked, for each well-formed one, that the value
//! built at generic dimensions j, k and THEN restricted to a face (j = ε, k = ε, j = k) converts
//! with the same term written at that face. This file keeps that generator as a test, so the
//! property stays checked while the kernel's value layer changes. Ported: coe along a line of
//! composite types applied to a neutral element, hcom inside a composite type with a neutral tube
//! and cap, and the three rules at V (coe along, coe across, hcom);
//! not ported (worth adding next): its box-valued element
//! family, where coe at a composite meets a canonical box rather than a neutral, and its family
//! with V- and composite-typed caps. Two deliberate deviations: the univalence line is over an
//! ABSTRACT equivalence e rather than a concrete one (the data is neutral either way, and a vin's
//! printed annotation is then the variable e, an inferable term, so normal forms re-admit), and
//! the composite's cap may itself be the univalence line at the type line's variable, so that
//! coe at a composite does real work on its cap line too.
//!
//! Restriction after building is the point, so the element is bound by a `let` where j and k are
//! generic, and in_s compares the VARIABLE with each face's term under that face.
//!
//! Everything goes through antt_text::Session — source text in, verdict out — so nothing here
//! depends on the kernel's value representation. A configuration whose composite TYPE is
//! ill-formed (two tubes disagreeing where both hold, or a tube disagreeing with the cap) is
//! rejected by the kernel with BoundaryMismatch in 'g', the definition that merely states the
//! operation, and is skipped; any other error — a front-end error anywhere, another kind in 'g',
//! or any error in a 'coh*' definition — fails the test.
//! Every few well-formed results the normal form of 'g' is also written back as a definition at
//! the same type and proved equal to 'g' by a reflexivity path: the kernel's own output (the boxes
//! and vins the rules build) must pass the rules' premises again. The default test runs every V
//! configuration and a deterministic 1-in-101 stride of the composite families (about a thousand
//! configurations, seconds); the #[ignore]d one runs all of them (about a hundred thousand,
//! several minutes: cargo test -p antt --test universe_coherence -- --ignored).

#[path = "common/core_text.rs"]
mod core_text;

use std::collections::BTreeMap;

use antt_text::FrontErrorKind;

/// Shared by every generated file: booleans and the univalence line of an abstract equivalence.
const PRELUDE: &str = "data Bool : Type 0 where\n  true  : Bool\n  false : Bool\n\nua : Equiv {0} Bool Bool → Path (Type 0) Bool Bool\nua = λ e. ⟨x⟩ V x Bool Bool e\n\n";

/// Dimension atoms a configuration draws from: x is the bound variable of a type line; j, k are
/// the free dimensions every definition abstracts over.
const DIMS: [&str; 5] = ["0", "1", "x", "j", "k"];

/// The (r, r') pairs an operation runs between: the endpoints, an endpoint and a free dimension,
/// two free dimensions, and the diagonals r = r'. (The j ↔ k mirror images of the mixed pairs are
/// covered for the composite families by the symmetric tube enumeration and the separate j- and
/// k-face checks, and for the V families, where V sits at j, in kind by the pairs listed.)
const ENDS: [(&str, &str); 10] = [
    ("0", "1"),
    ("1", "0"),
    ("0", "j"),
    ("j", "0"),
    ("1", "k"),
    ("k", "1"),
    ("j", "k"),
    ("k", "j"),
    ("j", "j"),
    ("k", "k"),
];

/// The faces a neutral hcom tube may sit on.
const PSIS: [(&str, &str); 5] = [("j", "0"), ("j", "1"), ("k", "0"), ("k", "1"), ("j", "k")];

/// A type line in z: the constant line Bool, the univalence line 'ua e @ z', or the univalence
/// line frozen at the TYPE line's variable, 'ua e @ x' (constant in z, varying in x).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Line {
    Const,
    Ua,
    UaAtX,
}
const LINES: [Line; 3] = [Line::Const, Line::Ua, Line::UaAtX];

/// A face substitution: (variable, replacement) pairs.
type Face<'a> = [(&'static str, &'a str)];

/// A dimension atom under a face substitution.
fn at<'a>(d: &'a str, face: &Face<'a>) -> &'a str {
    face.iter().find(|(v, _)| *v == d).map_or(d, |(_, r)| r)
}

/// What stands under the face `a = b`, both already under the face substitution: `body`, or the
/// empty system where the substitution has made the face false. That is a dead position
/// (docs/kernel/cubical.md "Dead positions"). `body` could stay there too.
fn under(a: &str, b: &str, body: String) -> String {
    match (a, b) {
        ("0", "1") | ("1", "0") => "[]".to_string(),
        _ => body,
    }
}

/// A type line's body at binder z, under a face substitution.
fn line(l: Line, face: &Face<'_>) -> String {
    match l {
        Line::Const => "Bool".to_string(),
        Line::Ua => "ua e @ z".to_string(),
        Line::UaAtX => format!("ua e @ {x}", x = at("x", face)),
    }
}

/// A formal composite type 'hcom s s2 (Type 0) [a = b ↦ z. B | ...] A'.
#[derive(Clone, Debug)]
struct Composite {
    s: &'static str,
    s2: &'static str,
    tubes: Vec<(&'static str, &'static str, Line)>,
    /// the cap A: Bool, or the univalence line at the type line's variable (never Line::Ua —
    /// there is no z at the cap)
    cap: Line,
}

impl Composite {
    fn render(&self, face: &Face<'_>) -> String {
        let tubes: Vec<String> = self
            .tubes
            .iter()
            .map(|&(a, b, l)| {
                let (a, b) = (at(a, face), at(b, face));
                format!("{a} = {b} ↦ z. {body}", body = under(a, b, line(l, face)))
            })
            .collect();
        format!(
            "hcom {s} {s2} (Type 0) [{tubes}] ({cap})",
            s = at(self.s, face),
            s2 = at(self.s2, face),
            tubes = tubes.join(" | "),
            cap = line(self.cap, face),
        )
    }

    fn mentions_x(&self) -> bool {
        self.s == "x"
            || self.s2 == "x"
            || self.cap == Line::UaAtX
            || self
                .tubes
                .iter()
                .any(|&(a, b, l)| a == "x" || b == "x" || l == Line::UaAtX)
    }
}

/// Every composite-type shape: s ≠ s2 over all atoms (s = s2 is the cap type itself and
/// exercises nothing); one tube — any variable = any other atom, along any of the three lines —
/// over either cap; or two tubes on different variables, the second along the constant or the
/// univalence line, over the constant cap.
fn composites() -> Vec<Composite> {
    let eqs: Vec<(&str, &str)> = ["x", "j", "k"]
        .into_iter()
        .flat_map(|a| {
            DIMS.into_iter()
                .filter(move |&b| b != a)
                .map(move |b| (a, b))
        })
        .collect();
    let mut out = Vec::new();
    for s in DIMS {
        for s2 in DIMS {
            if s == s2 {
                continue;
            }
            for (i, &(a, b)) in eqs.iter().enumerate() {
                for la in LINES {
                    for cap in [Line::Const, Line::UaAtX] {
                        out.push(Composite {
                            s,
                            s2,
                            tubes: vec![(a, b, la)],
                            cap,
                        });
                    }
                    for &(c, d) in &eqs[i + 1..] {
                        if c == a {
                            continue;
                        }
                        for lc in [Line::Const, Line::Ua] {
                            out.push(Composite {
                                s,
                                s2,
                                tubes: vec![(a, b, la), (c, d, lc)],
                                cap: Line::Const,
                            });
                        }
                    }
                }
            }
        }
    }
    out
}

fn v(d: &str) -> String {
    format!(
        "V {d} {a} Bool {e}",
        a = under(d, "0", "Bool".to_string()),
        e = under(d, "0", "e".to_string())
    )
}

/// One configuration: which rule, at which type, between which dimensions.
#[derive(Clone, Copy, Debug)]
enum Config<'c> {
    /// 'coe r r2 (x. H x) (m j k)' along a line of composite types, m neutral
    CoeAtComposite {
        h: &'c Composite,
        r: &'static str,
        r2: &'static str,
    },
    /// 'hcom r r2 H [ψ ↦ y. m y j k] (m r j k)' IN a composite type (no line variable: the
    /// composite's own dimensions are j, k), tube and cap neutral
    HComInComposite {
        h: &'c Composite,
        r: &'static str,
        r2: &'static str,
        psi: (&'static str, &'static str),
    },
    /// coe along 'x. V x Bool Bool e'
    CoeAlongV { r: &'static str, r2: &'static str },
    /// coe along 'x. V j Bool Bool e' — constant in x, the V dimension a free one
    CoeAcrossV { r: &'static str, r2: &'static str },
    /// hcom at 'V j Bool Bool e' with a neutral tube on ψ
    HComAtV {
        r: &'static str,
        r2: &'static str,
        psi: (&'static str, &'static str),
    },
}

/// A term renderer under a face substitution.
type Render<'c> = Box<dyn Fn(&Face<'_>) -> String + 'c>;

/// One rendered file, with the binder telescope and result type of its 'g' kept apart for the
/// re-admission check.
struct Generated {
    src: String,
    /// '(e : …) (m : …) (j k : 𝕀)'
    binders: String,
    /// the type of 'g e m j k'
    ty: String,
}

impl Config<'_> {
    fn family(&self) -> &'static str {
        match self {
            Config::CoeAtComposite { .. } => "coe at composite",
            Config::HComInComposite { .. } => "hcom in composite",
            Config::CoeAlongV { .. } => "coe along V",
            Config::CoeAcrossV { .. } => "coe across V",
            Config::HComAtV { .. } => "hcom at V",
        }
    }

    fn at_v(&self) -> bool {
        matches!(
            self,
            Config::CoeAlongV { .. } | Config::CoeAcrossV { .. } | Config::HComAtV { .. }
        )
    }

    /// m's declared type, the type of 'g e m j k' under a face, and g's body under a face.
    fn parts(&self) -> (String, Render<'_>, Render<'_>) {
        match *self {
            Config::CoeAtComposite { h, r, r2 } => (
                format!("(m : (j k : 𝕀) → {})", h.render(&[("x", r)])),
                Box::new(move |face| {
                    let mut with_x = face.to_vec();
                    with_x.push(("x", at(r2, face)));
                    h.render(&with_x)
                }),
                Box::new(move |face| {
                    format!(
                        "coe {r} {r2} (x. {h}) (m {j} {k})",
                        r = at(r, face),
                        r2 = at(r2, face),
                        h = h.render(face),
                        j = at("j", face),
                        k = at("k", face)
                    )
                }),
            ),
            Config::HComInComposite { h, r, r2, psi } => (
                format!("(m : (y j k : 𝕀) → {})", h.render(&[])),
                Box::new(move |face| h.render(face)),
                Box::new(move |face| {
                    let (a, b, j, k) = (
                        at(psi.0, face),
                        at(psi.1, face),
                        at("j", face),
                        at("k", face),
                    );
                    format!(
                        "hcom {r} {r2} ({h}) [{a} = {b} ↦ y. {tube}] (m {r} {j} {k})",
                        r = at(r, face),
                        r2 = at(r2, face),
                        h = h.render(face),
                        tube = under(a, b, format!("m y {j} {k}")),
                    )
                }),
            ),
            Config::CoeAlongV { r, r2 } => (
                format!("(m : (x j k : 𝕀) → {})", v("x")),
                Box::new(move |face| v(at(r2, face))),
                Box::new(move |face| {
                    format!(
                        "coe {r} {r2} (x. {vx}) (m {r} {j} {k})",
                        r = at(r, face),
                        r2 = at(r2, face),
                        vx = v("x"),
                        j = at("j", face),
                        k = at("k", face)
                    )
                }),
            ),
            Config::CoeAcrossV { r, r2 } => (
                format!("(m : (x j k : 𝕀) → {})", v("j")),
                Box::new(move |face| v(at("j", face))),
                Box::new(move |face| {
                    format!(
                        "coe {r} {r2} (x. {vj}) (m {r} {j} {k})",
                        r = at(r, face),
                        r2 = at(r2, face),
                        vj = v(at("j", face)),
                        j = at("j", face),
                        k = at("k", face)
                    )
                }),
            ),
            Config::HComAtV { r, r2, psi } => (
                format!("(m : (y j k : 𝕀) → {})", v("j")),
                Box::new(move |face| v(at("j", face))),
                Box::new(move |face| {
                    let (a, b, j, k) = (
                        at(psi.0, face),
                        at(psi.1, face),
                        at("j", face),
                        at("k", face),
                    );
                    format!(
                        "hcom {r} {r2} ({vj}) [{a} = {b} ↦ y. {tube}] (m {r} {j} {k})",
                        r = at(r, face),
                        r2 = at(r2, face),
                        vj = v(j),
                        tube = under(a, b, format!("m y {j} {k}")),
                    )
                }),
            ),
        }
    }

    /// The file: 'g e m j k' states the operation; cohJ, cohK, cohJK put the generic value, let-bound, in
    /// the Sub type whose faces are the operation's body written at j = 0 ∨ j = 1, k = 0 ∨ k = 1,
    /// j = k — never g applied at the face, which a same-head comparison would accept without
    /// evaluating anything.
    fn render(&self) -> Generated {
        let (decl_m, ty, body) = self.parts();
        let binders = format!("(e : Equiv {{0}} Bool Bool) {decl_m} (j k : 𝕀)");
        let t = ty(&[]);
        let g = format!(
            "g : {binders} → {t}\ng = λ e m (j k : 𝕀). {b}\n\n",
            b = body(&[])
        );
        let coh_j = format!(
            "cohJ : {binders} → Sub ({t}) [j = 0 ∨ j = 1 ↦ [j = 0 ↦ {b0} | j = 1 ↦ {b1}]]\ncohJ = λ e m (j k : 𝕀). let v : {t} = g e m j k in in_s v\n\n",
            b0 = body(&[("j", "0")]),
            b1 = body(&[("j", "1")])
        );
        let coh_k = format!(
            "cohK : {binders} → Sub ({t}) [k = 0 ∨ k = 1 ↦ [k = 0 ↦ {b0} | k = 1 ↦ {b1}]]\ncohK = λ e m (j k : 𝕀). let v : {t} = g e m j k in in_s v\n\n",
            b0 = body(&[("k", "0")]),
            b1 = body(&[("k", "1")])
        );
        let coh_jk = format!(
            "cohJK : {binders} → Sub ({t}) [j = k ↦ {b}]\ncohJK = λ e m (j k : 𝕀). let v : {t} = g e m j k in in_s v\n",
            b = body(&[("k", "j")])
        );
        Generated {
            src: format!("{PRELUDE}{g}{coh_j}{coh_k}{coh_jk}"),
            binders,
            ty: t,
        }
    }
}

/// Every configuration, in a fixed order; cheap to build, rendered on demand.
fn all_configs(comps: &[Composite]) -> Vec<Config<'_>> {
    let mut out = Vec::new();
    for h in comps {
        for (r, r2) in ENDS {
            out.push(Config::CoeAtComposite { h, r, r2 });
        }
    }
    for h in comps.iter().filter(|h| !h.mentions_x()) {
        for (r, r2) in ENDS {
            for psi in PSIS {
                out.push(Config::HComInComposite { h, r, r2, psi });
            }
        }
    }
    for (r, r2) in ENDS {
        out.push(Config::CoeAlongV { r, r2 });
        out.push(Config::CoeAcrossV { r, r2 });
        for psi in PSIS {
            out.push(Config::HComAtV { r, r2, psi });
        }
    }
    out
}

#[derive(Default, Debug)]
struct Family {
    tried: usize,
    well_formed: usize,
}

#[derive(Default, Debug)]
struct Tally {
    families: BTreeMap<&'static str, Family>,
    readmitted: usize,
    /// configurations whose composite type was ill-formed (skipped, not test cases)
    skipped: usize,
    /// incoherent faces, front-end errors and failed re-admissions, each with its file
    failures: Vec<String>,
}

impl Tally {
    fn tried(&self) -> usize {
        self.families.values().map(|f| f.tried).sum()
    }
    fn well_formed(&self) -> usize {
        self.families.values().map(|f| f.well_formed).sum()
    }
}

/// Run the configurations; re-admit the normal form of every 'readmit_every'-th well-formed
/// result (normal forms are large, so this is rarer than the coherence check).
fn run<'c>(configs: impl Iterator<Item = Config<'c>>, readmit_every: usize) -> Tally {
    let mut tally = Tally::default();
    for cfg in configs {
        let family = cfg.family();
        let Generated { src, binders, ty } = cfg.render();
        let fam = tally.families.entry(family).or_default();
        fam.tried += 1;
        let mut session = core_text::session(antt_terms::StackBudget::UNLIMITED);
        match session.load(&src) {
            Ok(_) => {
                fam.well_formed += 1;
                if tally.well_formed() % readmit_every == 0 {
                    let nf = session
                        .normal_form("g", core_text::BY)
                        .expect("g was admitted");
                    let again = format!(
                        "gNf : {binders} → {ty}\ngNf = {nf}\n\ngSame : {binders} → Path ({ty}) (g e m j k) (gNf e m j k)\ngSame = λ e m (j k : 𝕀). ⟨_⟩ g e m j k\n"
                    );
                    match session.load(&again) {
                        Ok(_) => tally.readmitted += 1,
                        Err(e) => tally.failures.push(format!(
                            "{family}, re-admission: [{}] in {:?}: {}\n--- file ---\n{src}\n--- then ---\n{again}",
                            e.kind.name(),
                            e.definition,
                            e.message
                        )),
                    }
                }
            }
            // the composite type itself is ill-formed — two tubes disagreeing where both hold, or
            // a tube disagreeing with the cap; the only way a generated configuration fails to be
            // a test case — and is skipped
            Err(e)
                if e.definition.as_deref() == Some("g")
                    && e.kind
                        == FrontErrorKind::Kernel(antt_terms::ErrorKind::BoundaryMismatch) =>
            {
                tally.skipped += 1;
            }
            Err(e) => {
                tally.failures.push(format!(
                    "{family}: [{}] in {:?}: {}\n--- file ---\n{src}",
                    e.kind.name(),
                    e.definition,
                    e.message
                ));
            }
        }
    }
    tally
}

fn check(tally: &Tally) {
    assert!(
        tally.failures.is_empty(),
        "{} incoherent configuration(s), front-end error(s) or failed re-admission(s) among {} well-formed; first:\n{}",
        tally.failures.len(),
        tally.well_formed(),
        tally.failures[0]
    );
    let families: Vec<&str> = tally.families.keys().copied().collect();
    assert_eq!(
        families,
        [
            "coe across V",
            "coe along V",
            "coe at composite",
            "hcom at V",
            "hcom in composite"
        ],
        "a family of configurations was not run at all"
    );
    for (name, fam) in &tally.families {
        assert!(
            fam.well_formed > 0,
            "no well-formed configuration in family '{name}' ({} tried)",
            fam.tried
        );
    }
    assert!(
        4 * tally.well_formed() >= tally.tried(),
        "only {} of {} configurations were well-formed — the generator has drifted from the front end's syntax or the typing rules, and the test is close to vacuous",
        tally.well_formed(),
        tally.tried()
    );
    assert!(tally.readmitted > 0, "no normal form was re-admitted");
}

/// Every V configuration and a deterministic 1-in-101 stride of the composite families: about
/// a thousand configurations.
#[test]
fn face_restriction_coherence_sampled() {
    antt_terms::with_large_stack(|_| {
        let comps = composites();
        let configs = all_configs(&comps);
        assert!(
            configs.len() > 50_000,
            "the generator shrank: {} configurations",
            configs.len()
        );
        let sampled = configs
            .iter()
            .enumerate()
            .filter(|(i, c)| c.at_v() || i % 101 == 0)
            .map(|(_, c)| *c);
        let tally = run(sampled, 7);
        eprintln!(
            "{} configurations sampled, {} well-formed, {} normal forms re-admitted, {} ill-formed composite types skipped",
            tally.tried(),
            tally.well_formed(),
            tally.readmitted,
            tally.skipped
        );
        check(&tally);
    });
}

/// Every configuration (about a hundred thousand; several minutes).
#[test]
#[ignore]
fn face_restriction_coherence_exhaustive() {
    antt_terms::with_large_stack(|_| {
        let comps = composites();
        let configs = all_configs(&comps);
        let tally = run(configs.iter().copied(), 50);
        eprintln!(
            "{} configurations, {} well-formed, {} normal forms re-admitted, {} ill-formed composite types skipped",
            tally.tried(),
            tally.well_formed(),
            tally.readmitted,
            tally.skipped
        );
        check(&tally);
    });
}
