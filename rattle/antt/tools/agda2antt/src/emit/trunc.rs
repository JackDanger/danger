// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Truncation-style higher inductive types. antt's schema has no recursive arguments of PATH
//! type, so a constructor of the set-truncation shape
//!     squash : (x y : D p̄) (p q : x ≡ y) → p ≡ q                        (Agda's 'isSet (D p̄)')
//! is generated as hub and spoke over the support module's circle Sp (port/cubical/src/Cubical/
//! Core/HubSpoke.antt, hand-written):
//!     hub   : (f : Sp → D p̄) → D p̄
//!     spoke : (s : Sp) (f : Sp → D p̄) (i : 𝕀) → D p̄ [ i = 0 ↦ hub f | i = 1 ↦ f s ]
//! and one of the groupoid-truncation shape, one pair of binders more,
//!     squash : (x y : D p̄) (p q : x ≡ y) (r s : p ≡ q) → r ≡ s        (Agda's 'isGroupoid (D p̄)')
//! as the same two constructors over its sphere Sp², named hub₃/spoke₃ (HoTT Book §7.3: the
//! n-truncation's spokes range over Sⁿ⁺¹; the subscript is the h-level, as in the library's
//! ∥_∥₃/squash₃). The original name becomes a definition (squash = hub_spoke→IsSet (D p̄) hub spoke,
//! resp. hub_spoke→IsGroupoid (D p̄) hub₃ spoke₃), and a function whose Agda clauses matched
//! 'squash x y p q i j' ('… r s i j k') is emitted as one 'elim' whose hub and spoke cases come from
//! the support module's discharge lemmas for that level, applied to the "target is a family of
//! sets (groupoids)" evidence read off the Agda clause's body (decl.rs, trunc_elim).

use super::Emitter;
use super::cx::Cx;
use super::sig::Sig;
use super::term::{CORE_PATH, PATH_EQ};
use crate::antt::{self, Dim, EArg, Ex, LamB};
use crate::syntax::{Defn, QName, Term, Visibility};
use std::collections::HashSet;
use std::rc::Rc;

pub const HUBSPOKE_MODULE: &str = "Cubical.Core.HubSpoke";

/// The constructors this rewriting gives a truncation (Trunc::hub, Trunc::spoke).
pub const GENERATED_CONSTRUCTORS: [&str; 4] = ["hub", "spoke", "hub₃", "spoke₃"];

/// The names of the support module that this rewriting writes as text (Trunc::sphere and the
/// rest): binders and parameters keep off them and an import so spelled is written qualified
/// (emit_module's taboo), and beside one of the module's own names of that spelling they are
/// written qualified themselves (Emitter::hubspoke). A unit test below checks that every name
/// Trunc's methods return is in the list.
pub const SUPPORT_NAMES: [&str; 8] = [
    "Sp",
    "Sp²",
    "hub_spoke→IsSet",
    "hub_spoke→IsGroupoid",
    "set_hub",
    "gpd_hub",
    "set_spoke",
    "gpd_spoke",
];

/// Which truncation a squash-shaped constructor states, by the number of binder PAIRS before its
/// final path: (x y : T) (p q : x ≡ y) → p ≡ q makes T a set, one more pair (r s : p ≡ q) → r ≡ s a
/// groupoid. It decides the sphere the spokes range over and every name the generated declaration
/// and the support module use, so that the two levels can meet in one module (SetTruncation.
/// Properties imports ∥_∥₂'s hub/spoke and declares rec→Gpd's groupoid-truncated H): the names of
/// one level never shadow the other's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Trunc {
    Set,
    Groupoid,
}

impl Trunc {
    fn of_pairs(pairs: usize) -> Option<Trunc> {
        // one pair, (x y : T) → x ≡ y, is the propositional truncation: a recursive path
        // constructor between two point arguments, inside the schema as it stands when spelled
        // out (data_decl's ordinary path_target; written 'isProp T' by name it reaches antt as
        // written, like any constructor typed through a definition path_target does not open);
        // four or more (2-groupoids, ∥_∥₄) have no support module yet and are left as written,
        // for antt to refuse
        match pairs {
            2 => Some(Trunc::Set),
            3 => Some(Trunc::Groupoid),
            _ => None,
        }
    }
    /// the support module's sphere the spokes range over: the circle, the 2-sphere
    pub fn sphere(self) -> &'static str {
        match self {
            Trunc::Set => "Sp",
            Trunc::Groupoid => "Sp²",
        }
    }
    /// the generated constructors' names
    pub fn hub(self) -> &'static str {
        match self {
            Trunc::Set => "hub",
            Trunc::Groupoid => "hub₃",
        }
    }
    pub fn spoke(self) -> &'static str {
        match self {
            Trunc::Set => "spoke",
            Trunc::Groupoid => "spoke₃",
        }
    }
    /// the support lemma the original constructor is defined by: T is a set / a groupoid
    fn truncated(self) -> &'static str {
        match self {
            Trunc::Set => "hub_spoke→IsSet",
            Trunc::Groupoid => "hub_spoke→IsGroupoid",
        }
    }
    /// the hub and spoke methods of an eliminator into a family of sets / of groupoids
    fn dep_hub(self) -> &'static str {
        match self {
            Trunc::Set => "set_hub",
            Trunc::Groupoid => "gpd_hub",
        }
    }
    fn dep_spoke(self) -> &'static str {
        match self {
            Trunc::Set => "set_spoke",
            Trunc::Groupoid => "gpd_spoke",
        }
    }
}

impl Emitter<'_> {
    /// Is constructor 'c' (of a data type with 'pars' parameters) of a truncation shape, and which?
    /// The shape is read through definitions: the library states such constructors as 'isSet T' /
    /// 'isGroupoid T' as often as it spells them out, and isGroupoid, isSet, isProp, Path are all
    /// one-clause definitions over variable patterns, which unfold_once sees through (and nothing
    /// else: a head it cannot unfold syntactically ends the reading, and the constructor is left as
    /// written).
    pub fn squash_shape(&self, c: &QName, pars: usize) -> Option<Trunc> {
        let e = self.entry(c)?;
        // (an erased constructor is left as written, where its mark is a hole: decl.rs data_decl)
        if matches!(e.defn, Defn::DataCons { erased: true, .. }) {
            return None;
        }
        let (data, _) = self.ctors.get(c)?;
        // an unindexed type only: the hub of an indexed family would have to take its target's
        // indices from somewhere, and no truncated indexed family is in view — left as written
        if self.sig(data)?.binders.len() != pars {
            return None;
        }
        let mut ty: Term = (*e.ty).clone();
        for _ in 0..pars {
            match ty {
                Term::Pi(_, _, b) => ty = (*b).clone(),
                _ => return None,
            }
        }
        // 'D p̄' at exactly the declaration's parameters (Agda makes a constructor quantify them
        // first, in order), seen from under 'shift' further binders
        let is_d = |t: &Term, shift: usize| {
            matches!(t, Term::Def(f, args) if f == data && args.len() == pars
                && args.iter().enumerate().all(|(k, a)|
                    matches!(&*a.value, Term::Var(v, sp) if *v == pars - 1 - k + shift && sp.is_empty())))
        };
        // '_≡_ {ℓ} {A} a b' or 'Path {ℓ} A a b' with a, b the variables at de Bruijn indices a, b
        let is_path_of = |t: &Term, a: usize, b: usize| {
            matches!(t, Term::Def(f, args) if (f.is(PATH_EQ) || f.is(CORE_PATH)) && args.len() == 4
                && matches!(&*args[2].value, Term::Var(x, xs) if *x == a && xs.is_empty())
                && matches!(&*args[3].value, Term::Var(y, ys) if *y == b && ys.is_empty()))
        };
        // pairs of binders — (x y : D p̄), then (p q : x ≡ y), then (r s : p ≡ q) … — each after
        // the first typed by the path type between the previous pair's two variables, ending in
        // that path type for the last pair
        let mut pairs = 0;
        loop {
            ty = self.unfold_to_shape(ty, &is_path_of);
            match ty {
                Term::Pi(x, _, t1) => {
                    let Term::Pi(y, _, t2) = self.unfold_to_shape((*t1).clone(), &is_path_of)
                    else {
                        return None;
                    };
                    let ok = if pairs == 0 {
                        is_d(&x.value, 0) && is_d(&y.value, 1)
                    } else {
                        // under the previous pair (…, u, v) x's type sees u = 1, v = 0; y's, one
                        // binder later, u = 2, v = 1
                        is_path_of(&x.value, 1, 0) && is_path_of(&y.value, 2, 1)
                    };
                    if !ok {
                        return None;
                    }
                    pairs += 1;
                    ty = (*t2).clone();
                }
                ref t if pairs > 0 && is_path_of(t, 1, 0) => return Trunc::of_pairs(pairs),
                _ => return None,
            }
        }
    }

    /// δ-unfold the head of a type until it is a Π or a path type between two variables (the two
    /// shapes squash_shape reads), or cannot be unfolded: 'isGroupoid T' ↦ '(a b : T) → isSet
    /// (Path T a b)', 'isSet X' ↦ '(x y : X) → isProp (x ≡ y)', 'isProp X' ↦ '(x y : X) → x ≡ y'.
    /// A path type is tested BEFORE unfolding, since '_≡_' and 'Path' are themselves definitions
    /// (over PathP) that unfold_once would open.
    fn unfold_to_shape(
        &self,
        mut t: Term,
        is_path_of: &dyn Fn(&Term, usize, usize) -> bool,
    ) -> Term {
        // (bounded: the h-level definitions nest three deep; a cycle of definitions cannot come
        // out of Agda, but a bound costs nothing)
        for _ in 0..8 {
            match &t {
                Term::Def(f, args) if !is_path_of(&t, 1, 0) && !is_path_of(&t, 2, 1) => {
                    match self.unfold_once(f, args) {
                        Some(u) => t = u,
                        None => return t,
                    }
                }
                _ => return t,
            }
        }
        t
    }

    /// For a data type: its truncation constructor and the truncation's level, if any.
    pub fn squash_of(&self, data: &QName) -> Option<(QName, Trunc)> {
        let Some(Defn::Data { pars, cons }) = self.entry(data).map(|e| &e.defn) else {
            return None;
        };
        cons.iter()
            .find_map(|c| self.squash_shape(c, *pars).map(|lv| (c.clone(), lv)))
    }

    /// Does this constructor belong to a data type rewritten to hub/spoke?
    pub fn in_squashed_type(&self, c: &QName) -> bool {
        self.ctors
            .get(c)
            .is_some_and(|(d, _)| self.squash_of(d).is_some())
    }

    /// The recursive fields of constructor c (positions among its proper arguments, past the
    /// type's parameters), and whether each is infinitary — a FUNCTION into the type,
    /// 'hub : (f : S₊ n → ∥ A ∥ n) → ∥ A ∥ n'.
    pub fn recursive_fields(&self, c: &QName) -> Vec<(usize, bool)> {
        let Some((d, npars)) = self.ctors.get(c) else {
            return Vec::new();
        };
        let Some(sig) = self.sig(c) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for (j, b) in sig.binders.iter().enumerate().skip(*npars) {
            let mut t: &Term = &b.ty;
            let mut pis = 0;
            while let Term::Pi(_, _, body) = t {
                t = body;
                pis += 1;
            }
            if matches!(t, Term::Def(f, _) if f == d) {
                out.push((j - npars, pis > 0));
            }
        }
        out
    }

    /// Is c a constructor of a data type one of whose constructors has an infinitary field?
    pub fn in_infinitary_type(&self, c: &QName) -> bool {
        let Some((d, _)) = self.ctors.get(c) else {
            return false;
        };
        let Some(Defn::Data { cons, .. }) = self.entry(d).map(|e| &e.defn) else {
            return false;
        };
        cons.iter()
            .any(|k| self.recursive_fields(k).iter().any(|(_, inf)| *inf))
    }

    pub fn hubspoke(&self, name: &'static str) -> Ex {
        Ex::name(self.hubspoke_name(name))
    }

    /// A support name as it is written here: qualified where the module has a name of its own
    /// of that spelling, which antt would read instead.
    fn hubspoke_name(&self, name: &'static str) -> String {
        self.support2.borrow_mut().insert(name);
        if self.current_locals.borrow().contains(name) {
            self.qualified(HUBSPOKE_MODULE, name)
        } else {
            name.to_string()
        }
    }

    /// The two constructor lines that replace the squash constructor inside 'data D … where';
    /// 'target' is the printed 'D p̄'. Their three binders keep off the data type's parameter
    /// names ('avoid'), the words of 'target' and every spelling in 'taboo' (the set that no
    /// variable of the module may take).
    pub fn hub_spoke_ctor_lines(
        &self,
        target: &str,
        avoid: &[String],
        taboo: &HashSet<String>,
        lv: Trunc,
    ) -> String {
        self.fired("truncation");
        let sp = self.hubspoke_name(lv.sphere());
        let (hub, spoke) = (lv.hub(), lv.spoke());
        // binder names that no parameter of the data type uses (SetCoequalizer f g …), that are
        // no word of the target and that the module's taboo set does not hold
        let pick = |base: &str| {
            let mut n = base.to_string();
            while avoid.contains(&n)
                || taboo.contains(&n)
                || target
                    .split(|c: char| c.is_whitespace() || "(){}".contains(c))
                    .any(|t| t == n)
            {
                n.push('\'');
            }
            n
        };
        let (f, s, i) = (pick("f"), pick("s"), pick("i"));
        format!(
            "\n  {hub} : ({f} : {sp} → {target}) → {target}\n  {spoke} : ({s} : {sp}) → ({f} : {sp} → {target}) → ({i} : 𝕀) → {t} [ {i} = 0 ↦ {hub} {f} | {i} = 1 ↦ {f} {s} ]",
            t = if target.contains(' ') {
                format!("({target})")
            } else {
                target.to_string()
            }
        )
    }

    /// 'squash {ℓ…} : {params} → (x y : D p̄) → (p q : x ≡ y) → p ≡ q' (as the constructor's type
    /// was written — spelled out or 'isSet (D p̄)' / 'isGroupoid (D p̄)') as a definition over
    /// hub_spoke→IsSet / hub_spoke→IsGroupoid, emitted right after the data declaration of 'data'.
    pub fn squash_definition(
        &self,
        data: &QName,
        local: &str,
        sig: &Sig,
        pars: usize,
        lv: Trunc,
        cx: &mut Cx,
        m: &str,
    ) -> String {
        // Agda hides a constructor's parameters, and the original name used as a TERM
        // ('gtrunc x y', a Con, which carries no parameters) is printed without them (term.rs), so
        // the definition takes every parameter implicitly, whatever sig::compute decided for the
        // constructor's own type: stated through a definition ('isGroupoid (D p̄)') its syntactic
        // determinedness reading demotes them all, yet they ARE determined — by the (x y : D p̄)
        // pair squash_shape found through the definitions, which antt's check at the declaration
        // reaches by unfolding
        let mut sig = sig.clone();
        for b in sig.binders.iter_mut().take(pars) {
            if b.slot == super::sig::Slot::Explicit {
                b.slot = super::sig::Slot::Implicit;
            }
        }
        // Under --erasure Agda itself marks every parameter erased in a constructor's type, also
        // those that are printed as indices. (One that the source marks is a hole in the data type's
        // own head.)
        let agda_pars = match self.entry(data).map(|e| &e.defn) {
            Some(Defn::Data { pars, .. }) => *pars,
            _ => pars,
        };
        for b in sig.binders.iter_mut().take(agda_pars) {
            b.mark = None;
        }
        let sig = &sig;
        let head = self.signature_text_pub(local, sig, cx, m);
        // the left-hand side binds the parameters by name and nothing else
        let (_, _, mut names) = self.open_sig_pub(sig, pars, cx, m);
        let labels = super::decl::variables_beside_labels(sig, &mut names, cx);
        let mut lhs = vec![local.to_string()];
        for ((b, n), label) in sig.binders.iter().take(pars).zip(&names).zip(&labels) {
            match b.slot {
                super::sig::Slot::Implicit => {
                    self.pattern_vars.borrow_mut().insert(n.clone());
                    lhs.push(crate::antt::braced(&format!("{label} = {n}")))
                }
                super::sig::Slot::Explicit => {
                    self.pattern_vars.borrow_mut().insert(n.clone());
                    lhs.push(n.clone())
                }
                _ => {}
            }
        }
        // D p̄ under the parameters just opened (parameter k is the variable pars - 1 - k), with
        // its level arguments like any use of D in a term — built rather than read off the first
        // proper binder, which a constructor typed 'isGroupoid (D p̄)' does not have
        let d_ty = self.term(&self.applied_to_params(data, sig, pars), cx, m);
        cx.pop(pars);
        let body = Ex::app(
            self.hubspoke(lv.truncated()),
            vec![
                EArg::Ex(d_ty),
                EArg::Ex(hub_lambda(lv)),
                EArg::Ex(spoke_lambda(lv)),
            ],
        );
        format!("{head}\n{} = {}", lhs.join(" "), antt::show(&body))
    }

    /// 'D p̄' as an Agda term under D's 'pars' parameter binders (the first 'pars' of sig's).
    pub fn applied_to_params(&self, data: &QName, sig: &Sig, pars: usize) -> Term {
        let args: Vec<crate::syntax::Arg<Rc<Term>>> = sig.binders[..pars]
            .iter()
            .enumerate()
            .map(|(k, b)| crate::syntax::Arg {
                info: crate::syntax::ArgInfo {
                    visibility: if b.slot == super::sig::Slot::Explicit {
                        Visibility::Visible
                    } else {
                        Visibility::Hidden
                    },
                    relevant: true,
                    omega: true,
                },
                value: Rc::new(Term::Var(pars - 1 - k, vec![])),
            })
            .collect();
        Term::Def(data.clone(), args)
    }

    /// From the body of a squash clause, the evidence that the target is a family of sets
    /// (groupoids), as an Agda term in the clause's context: 'λ _. Bset' when the body is headed by
    /// a variable Bset (whose type is then isSet _ / isGroupoid _: the recursor into a constant
    /// family), or the 'h' argument of isOfHLevel→isOfHLevelDep n h … (n = 2, 3; h's type,
    /// (t : T) → isOfHLevel n (P t), is convertible with the (t : T) → isSet (P t) / isGroupoid (P t)
    /// the support lemma asks). None when the body has another shape or the evidence mentions a
    /// variable in 'dropped' (de Bruijn) — the squash pattern's own x y p q i j (r s k).
    pub fn set_evidence(&self, body: &Term, dropped: &HashSet<usize>) -> Option<Term> {
        let clean = |t: &Term| !dropped.iter().any(|x| t.mentions(*x));
        match body {
            Term::Var(x, _) if !dropped.contains(x) => Some(Term::Lam(
                Visibility::Visible,
                "_".into(),
                Rc::new(Term::Var(*x + 1, vec![])),
            )),
            Term::Def(f, args) if f.is("Cubical.Foundations.HLevels.isOfHLevel→isOfHLevelDep") => {
                // {ℓ}{ℓ'} n {A}{B} h …: h is the second visible argument
                let h = args
                    .iter()
                    .filter(|a| a.info.visibility == Visibility::Visible)
                    .nth(1)?;
                clean(&h.value).then(|| (*h.value).clone())
            }
            _ => None,
        }
    }

    /// set_hub T hubλ spokeλ P f fᴰ  (gpd_hub … one level up)
    pub fn dep_hub(&self, lv: Trunc, t: Ex, p: Ex, f: Ex, fd: Ex) -> Ex {
        Ex::app(
            self.hubspoke(lv.dep_hub()),
            vec![
                EArg::Ex(t),
                EArg::Ex(hub_lambda(lv)),
                EArg::Ex(spoke_lambda(lv)),
                EArg::Ex(p),
                EArg::Ex(f),
                EArg::Ex(fd),
            ],
        )
    }

    /// set_spoke T hubλ spokeλ P evid s f fᴰ i  (gpd_spoke … one level up)
    pub fn dep_spoke(&self, lv: Trunc, t: Ex, p: Ex, evid: Ex, s: Ex, f: Ex, fd: Ex, i: Ex) -> Ex {
        Ex::app(
            self.hubspoke(lv.dep_spoke()),
            vec![
                EArg::Ex(t),
                EArg::Ex(hub_lambda(lv)),
                EArg::Ex(spoke_lambda(lv)),
                EArg::Ex(p),
                EArg::Ex(evid),
                EArg::Ex(s),
                EArg::Ex(f),
                EArg::Ex(fd),
                EArg::Ex(i),
            ],
        )
    }
}

/// 'λ f. hub f': the constructor is handed to the support lemmas η-expanded (a constructor
/// constant of a parametrized type is not a closed function term on its own)
fn hub_lambda(lv: Trunc) -> Ex {
    Ex::lam(
        vec![LamB::Plain("f".into())],
        Ex::apply(Ex::name(lv.hub()), [Ex::name("f")]),
    )
}

fn spoke_lambda(lv: Trunc) -> Ex {
    Ex::lam(
        vec![
            LamB::Plain("s".into()),
            LamB::Plain("f".into()),
            LamB::Plain("i".into()),
        ],
        Ex::apply(
            Ex::name(lv.spoke()),
            [Ex::name("s"), Ex::name("f"), Ex::Dim(Dim::Var("i".into()))],
        ),
    )
}

#[cfg(test)]
mod tests {
    use super::{Emitter, Trunc};
    use crate::emit::Library;
    use crate::names::Names;
    use crate::syntax::{QName, Term};
    use std::collections::HashSet;
    use std::rc::Rc;

    // The h-level vocabulary as Agda dumps it from Cubical.Foundations.Prelude (cubical-0.9):
    // one-clause definitions over variable patterns, isGroupoid A = (a b : A) → isSet (Path A a b),
    // isSet A = (x y : A) → isProp (x ≡ y), isProp A = (x y : A) → x ≡ y, Path A a b = PathP _ a b.
    const PRELUDE: &str = r#"
(entry ["Cubical.Foundations.Prelude.isGroupoid" 1406 15283807859016429579] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi vrw "_" (sort (set (var 0))) (sort (set (var 1)))))) (function (clause (tel (b "ℓ" hrw (def ["Agda.Primitive.Level" 18 10880583612240331187])) (b "A" vrw (sort (set (var 0))))) (pats (arg hrw (pvar 1)) (arg vrw (pvar 0))) (pi vrw "a" (var 0) (pi vrw "b" (var 1) (def ["Cubical.Foundations.Prelude.isSet" 1398 15283807859016429579] (arg hrw (var 3)) (arg vrw (def ["Cubical.Core.Primitives.Path" 16 13768523453856539829] (arg hrw (var 3)) (arg vrw (var 2)) (arg vrw (var 1)) (arg vrw (var 0))))))))) (fixity non unrelated))
(entry ["Cubical.Foundations.Prelude.isSet" 1398 15283807859016429579] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi vrw "_" (sort (set (var 0))) (sort (set (var 1)))))) (function (clause (tel (b "ℓ" hrw (def ["Agda.Primitive.Level" 18 10880583612240331187])) (b "A" vrw (sort (set (var 0))))) (pats (arg hrw (pvar 1)) (arg vrw (pvar 0))) (pi vrw "x" (var 0) (pi vrw "y" (var 1) (def ["Cubical.Foundations.Prelude.isProp" 1390 15283807859016429579] (arg hrw (var 3)) (arg vrw (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 3)) (arg hrw (var 2)) (arg vrw (var 1)) (arg vrw (var 0))))))))) (fixity non unrelated))
(entry ["Cubical.Foundations.Prelude.isProp" 1390 15283807859016429579] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi vrw "_" (sort (set (var 0))) (sort (set (var 1)))))) (function (clause (tel (b "ℓ" hrw (def ["Agda.Primitive.Level" 18 10880583612240331187])) (b "A" vrw (sort (set (var 0))))) (pats (arg hrw (pvar 1)) (arg vrw (pvar 0))) (pi vrw "x" (var 0) (pi vrw "y" (var 1) (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 3)) (arg hrw (var 2)) (arg vrw (var 1)) (arg vrw (var 0))))))) (fixity non unrelated))
(entry ["Cubical.Core.Primitives.Path" 16 13768523453856539829] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi vrw "A" (sort (set (var 0))) (pi vrw "_" (var 0) (pi vrw "_" (var 1) (sort (set (var 3)))))))) (function (clause (tel (b "ℓ" hrw (def ["Agda.Primitive.Level" 18 10880583612240331187])) (b "A" vrw (sort (set (var 0)))) (b "a" vrw (var 0)) (b "b" vrw (var 1))) (pats (arg hrw (pvar 3)) (arg vrw (pvar 2)) (arg vrw (pvar 1)) (arg vrw (pvar 0))) (def ["Agda.Primitive.Cubical.PathP" 110 17266683046914518736] (arg hrw (var 3)) (arg vrw (lam v "_" (var 3))) (arg vrw (var 1)) (arg vrw (var 0))))) (fixity non unrelated))
"#;

    // data D {ℓ} (A : Type ℓ) : Type ℓ with a point constructor and one more constructor 'sq'
    // whose type past the two parameters is CODOMAIN (written under ℓ = var 1, A = var 0).
    fn library(codomain: &str) -> Library {
        let d = format!(
            r#"
(entry ["T.D" 1 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi vrw "A" (sort (set (var 0))) (sort (set (var 1)))))) (data 2 ["T.D.inc" 2 9] ["T.D.sq" 3 9]) (fixity non unrelated))
(entry ["T.D.inc" 2 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi vrw "a" (var 0) (def ["T.D" 1 9] (arg hrw (var 2)) (arg vrw (var 1))))))) (data-cons ["T.D" 1 9] ω) (fixity non unrelated))
(entry ["T.D.sq" 3 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) {codomain}))) (data-cons ["T.D" 1 9] ω) (fixity non unrelated))
(entry ["T.E" 4 9] (type (sort (set (unknown)))) (axiom) (fixity non unrelated))
"#
        );
        Library::parse(&format!("{PRELUDE}{d}")).unwrap()
    }
    fn sq() -> QName {
        QName {
            text: "T.D.sq".into(),
            idx: 3,
            module_hash: 9,
        }
    }
    fn shape(codomain: &str) -> Option<Trunc> {
        let lib = library(codomain);
        let names = Names::new(vec![]);
        let em = Emitter::new(&lib, &names, false);
        em.squash_shape(&sq(), 2)
    }
    const D_A: &str = r#"(def ["T.D" 1 9] (arg hrw (var 1)) (arg vrw (var 0)))"#;

    #[test]
    fn a_constructor_typed_through_the_h_level_definitions_is_read_as_the_truncation_it_states() {
        // sq : isGroupoid (D A) — three pairs of binders after unfolding: the groupoid truncation
        assert_eq!(
            shape(&format!(
                r#"(def ["Cubical.Foundations.Prelude.isGroupoid" 1406 15283807859016429579] (arg hrw (var 1)) (arg vrw {D_A}))"#
            )),
            Some(Trunc::Groupoid)
        );
        // sq : isSet (D A) — two pairs: the set truncation, as before
        assert_eq!(
            shape(&format!(
                r#"(def ["Cubical.Foundations.Prelude.isSet" 1398 15283807859016429579] (arg hrw (var 1)) (arg vrw {D_A}))"#
            )),
            Some(Trunc::Set)
        );
        // sq : isProp (D A) — one pair: the propositional truncation, a recursive path
        // constructor the schema has as it stands; not rewritten
        assert_eq!(
            shape(&format!(
                r#"(def ["Cubical.Foundations.Prelude.isProp" 1390 15283807859016429579] (arg hrw (var 1)) (arg vrw {D_A}))"#
            )),
            None
        );
        // isGroupoid of ANOTHER type is no truncation of D
        assert_eq!(
            shape(
                r#"(def ["Cubical.Foundations.Prelude.isGroupoid" 1406 15283807859016429579] (arg hrw (var 1)) (arg vrw (def ["T.E" 4 9])))"#
            ),
            None
        );
    }

    #[test]
    fn the_spelled_out_groupoid_truncation_is_read_like_the_defined_one() {
        // squash₃ : (x y : D A) (p q : x ≡ y) (r s : p ≡ q) → r ≡ s, as GroupoidTruncation.Base
        // writes it (the hidden type arguments of _≡_ are not inspected; 'unknown' here)
        let eq = |a: usize, b: usize| {
            format!(
                r#"(def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var {a})) (arg vrw (var {b})))"#
            )
        };
        let d_at = |shift: usize| {
            format!(
                r#"(def ["T.D" 1 9] (arg hrw (var {})) (arg vrw (var {})))"#,
                1 + shift,
                shift
            )
        };
        let spelled = format!(
            r#"(pi vrw "x" {} (pi vrw "y" {} (pi vrw "p" {} (pi vrw "q" {} (pi vrw "r" {} (pi vrw "s" {} {}))))))"#,
            d_at(0),
            d_at(1),
            eq(1, 0),
            eq(2, 1),
            eq(1, 0),
            eq(2, 1),
            eq(1, 0)
        );
        assert_eq!(shape(&spelled), Some(Trunc::Groupoid));
        // … the endpoints matter: (r s : p ≡ q) → s ≡ r is not the truncation
        let crossed = format!(
            r#"(pi vrw "x" {} (pi vrw "y" {} (pi vrw "p" {} (pi vrw "q" {} (pi vrw "r" {} (pi vrw "s" {} {}))))))"#,
            d_at(0),
            d_at(1),
            eq(1, 0),
            eq(2, 1),
            eq(1, 0),
            eq(2, 1),
            eq(0, 1)
        );
        assert_eq!(shape(&crossed), None);
        // … nor is x y ranging over D at other arguments than the declaration's parameters
        let other_args = format!(
            r#"(pi vrw "x" (def ["T.D" 1 9] (arg hrw (var 1)) (arg vrw (def ["T.E" 4 9]))) (pi vrw "y" (def ["T.D" 1 9] (arg hrw (var 2)) (arg vrw (def ["T.E" 4 9]))) (pi vrw "p" {} (pi vrw "q" {} {}))))"#,
            eq(1, 0),
            eq(2, 1),
            eq(1, 0)
        );
        assert_eq!(shape(&other_args), None);
    }

    #[test]
    fn the_groupoid_level_names_its_sphere_and_constructors_apart_from_the_set_level() {
        let lib = library(r#"(sort (set (var 1)))"#);
        let names = Names::new(vec![]);
        let em = Emitter::new(&lib, &names, false);
        assert_eq!(
            em.hub_spoke_ctor_lines("D A", &["A".to_string()], &HashSet::new(), Trunc::Groupoid),
            "\n  hub₃ : (f : Sp² → D A) → D A\n  spoke₃ : (s : Sp²) → (f : Sp² → D A) → (i : 𝕀) → (D A) [ i = 0 ↦ hub₃ f | i = 1 ↦ f s ]"
        );
        assert_eq!(
            em.hub_spoke_ctor_lines("D A", &["A".to_string()], &HashSet::new(), Trunc::Set),
            "\n  hub : (f : Sp → D A) → D A\n  spoke : (s : Sp) → (f : Sp → D A) → (i : 𝕀) → (D A) [ i = 0 ↦ hub f | i = 1 ↦ f s ]"
        );
        // the support module's names each level asks for
        assert!(em.support2.borrow().contains("Sp²") && em.support2.borrow().contains("Sp"));
        // (binder names step aside for a parameter called f)
        assert!(
            em.hub_spoke_ctor_lines("D f", &["f".to_string()], &HashSet::new(), Trunc::Groupoid)
                .starts_with("\n  hub₃ : (f' : Sp² → D f) → D f")
        );
        // (and for a spelling in the taboo set: a name part of an operator the module mentions, '_s_')
        let taboo: HashSet<String> = ["s".to_string()].into();
        assert!(
            em.hub_spoke_ctor_lines("D A", &["A".to_string()], &taboo, Trunc::Set)
                .contains("spoke : (s' : Sp) → (f : Sp → D A) → (i : 𝕀) → (D A) [ i = 0 ↦ hub f | i = 1 ↦ f s' ]")
        );
    }

    #[test]
    fn beside_an_own_name_of_its_spelling_the_sphere_is_written_qualified() {
        let lib = library(r#"(sort (set (var 1)))"#);
        let names = Names::new(vec![]);
        let em = Emitter::new(&lib, &names, false);
        em.current_locals.borrow_mut().insert("Sp".to_string());
        assert_eq!(
            em.hub_spoke_ctor_lines("D A", &["A".to_string()], &HashSet::new(), Trunc::Set),
            "\n  hub : (f : Cubical⋅Core⋅HubSpoke.Sp → D A) → D A\n  spoke : (s : Cubical⋅Core⋅HubSpoke.Sp) → (f : Cubical⋅Core⋅HubSpoke.Sp → D A) → (i : 𝕀) → (D A) [ i = 0 ↦ hub f | i = 1 ↦ f s ]"
        );
    }

    #[test]
    fn the_support_names_list_holds_every_name_the_two_levels_write() {
        for lv in [Trunc::Set, Trunc::Groupoid] {
            for name in [lv.sphere(), lv.truncated(), lv.dep_hub(), lv.dep_spoke()] {
                assert!(
                    super::SUPPORT_NAMES.contains(&name),
                    "{name} is not in SUPPORT_NAMES"
                );
            }
        }
    }

    #[test]
    fn the_family_of_groupoids_evidence_is_read_off_the_squash_clause_like_the_set_one() {
        use crate::syntax::{Arg, ArgInfo, Visibility};
        let lib = library(r#"(sort (set (var 1)))"#);
        let names = Names::new(vec![]);
        let em = Emitter::new(&lib, &names, false);
        let arg = |vis: Visibility, t: Term| Arg {
            info: ArgInfo {
                visibility: vis,
                relevant: true,
                omega: true,
            },
            value: Rc::new(t),
        };
        let v = |k: usize| Term::Var(k, vec![]);
        // Helim.fun (gtrunc x y p q α β i j k) = isOfHLevel→isOfHLevelDep 3 Pgpd (fun x) … i j k:
        // under (Pgpd = 10, η* = 9, x … k = 8 … 0) the evidence is Pgpd, the second visible
        // argument — unless it mentioned the pattern's own variables
        let dep = QName {
            text: "Cubical.Foundations.HLevels.isOfHLevel→isOfHLevelDep".into(),
            idx: 77,
            module_hash: 13958750333498793918,
        };
        let body = Term::Def(
            dep,
            vec![
                arg(Visibility::Hidden, Term::Unknown),
                arg(Visibility::Hidden, Term::Unknown),
                arg(Visibility::Visible, Term::Unknown), // the literal 3
                arg(Visibility::Hidden, Term::Unknown),
                arg(Visibility::Hidden, Term::Unknown),
                arg(Visibility::Visible, v(10)),
                arg(Visibility::Visible, v(8)),
            ],
        );
        let dropped: HashSet<usize> = (0..9).collect();
        assert_eq!(em.set_evidence(&body, &dropped), Some(v(10)));
        let tainted: HashSet<usize> = (0..11).collect();
        assert_eq!(em.set_evidence(&body, &tainted), None);
        // Hrec.fun (gtrunc …) = Cgpd (fun x) … i j k: a variable head is constant-family
        // evidence 'λ _. Cgpd' (one binder further out)
        assert_eq!(
            em.set_evidence(
                &Term::Var(10, vec![arg(Visibility::Visible, v(3))]),
                &dropped
            ),
            Some(Term::Lam(Visibility::Visible, "_".into(), Rc::new(v(11))))
        );
    }
}
