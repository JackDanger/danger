// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The model's table: Id, ℕ, Bool, ⊥, ⊤, ×, Both, Vec, Fin and Le. A test adds what else it needs by
//! [`Model::declare_data`], [`Model::declare_con`] and [`Model::declare_record`].

use super::{ConId, Model, NO_DECLARATION, RecId, SortId, Val};

/// `Id`: the first data type that [`Prelude::new`] declares. ps = (T, a), ē = (b) (2.2).
pub const ID: SortId = SortId(0);
/// `refl`: the first constructor.
pub const REFL: ConId = ConId(0);

/// Declares `Id` and `refl`, which must be a model's first data type and its first constructor.
pub fn declare_id(m: &mut Model) {
    let type0 = m.universe_value(0);
    let (t, t_value) = m.generic("T", type0);
    let (a, a_value) = m.generic("a", t_value);
    let (b, _) = m.generic("b", t_value);
    let id = m.declare_data("Id", 0, vec![t, a], vec![b]);
    let refl = m.declare_con(id, "refl", vec![], vec![a_value]);
    assert!(id == ID && refl == REFL);
}

/// A model with the table declared, and the table's names.
pub struct Prelude {
    /// The model.
    pub m: Model,
    /// `Type 0`.
    pub type0: Val,
    /// ℕ, the declaration.
    pub nat_sort: SortId,
    /// ℕ, the type.
    pub nat: Val,
    /// `zero`.
    pub zero: ConId,
    /// `suc : ℕ → ℕ`.
    pub suc: ConId,
    /// Bool, the declaration.
    pub bool_sort: SortId,
    /// Bool, the type.
    pub bool_ty: Val,
    /// `true`.
    pub tt: ConId,
    /// `false`.
    pub ff: ConId,
    /// ⊥, the type: a data type with no constructor.
    pub bottom: Val,
    /// ⊤, the declaration: a record with no field.
    pub top_rec: RecId,
    /// ⊤, the type.
    pub top: Val,
    /// Whose the fields of `A × B` are: nobody's. A × type is a record type with NO declaration, as the kernel's is to the elaborator ([`Model::sigma_value`]).
    pub pair: RecId,
    /// `Both A B`, the declaration: a DECLARED record of two fields, with parameters A and B. It is nominal, and no tuple pattern is read at it (8.1).
    pub both: RecId,
    /// `Vec (A : Type 0) : ℕ → Type 0`.
    pub vec: SortId,
    /// `nil : Vec A zero`.
    pub nil: ConId,
    /// `cons : (m : ℕ) (x : A) (xs : Vec A m) → Vec A (suc m)`.
    pub cons: ConId,
    /// `Fin : ℕ → Type 0`.
    pub fin: SortId,
    /// `fz : (k : ℕ) → Fin (suc k)`.
    pub fz: ConId,
    /// `fs : (k : ℕ) → Fin k → Fin (suc k)`.
    pub fs: ConId,
    /// `Le : ℕ → ℕ → Type 0`.
    pub le: SortId,
    /// `lz : (n : ℕ) → Le zero n`.
    pub lz: ConId,
    /// `ls : (m n : ℕ) → Le m n → Le (suc m) (suc n)`.
    pub ls: ConId,
}

impl Prelude {
    /// The model with the table.
    pub fn new() -> Prelude {
        let mut m = Model::new();
        let type0 = m.universe_value(0);

        declare_id(&mut m);

        let nat_sort = m.declare_data("ℕ", 0, vec![], vec![]);
        let nat = m.data_value(nat_sort, vec![], vec![]);
        let zero = m.declare_con(nat_sort, "zero", vec![], vec![]);
        let (n, _) = m.generic("n", nat);
        let suc = m.declare_con(nat_sort, "suc", vec![(n, false)], vec![]);

        let bool_sort = m.declare_data("Bool", 0, vec![], vec![]);
        let bool_ty = m.data_value(bool_sort, vec![], vec![]);
        let tt = m.declare_con(bool_sort, "true", vec![], vec![]);
        let ff = m.declare_con(bool_sort, "false", vec![], vec![]);

        let bottom_sort = m.declare_data("⊥", 0, vec![], vec![]);
        let bottom = m.data_value(bottom_sort, vec![], vec![]);

        let top_rec = m.declare_record("⊤", 0, vec![], vec![]);
        let top = m.record_value(top_rec, vec![]);

        let (pa, pa_value) = m.generic("A", type0);
        let (pb, pb_value) = m.generic("B", type0);
        let (fst, _) = m.generic("fst", pa_value);
        let (snd, _) = m.generic("snd", pb_value);
        let both = m.declare_record("Both", 0, vec![pa, pb], vec![fst, snd]);
        let pair = NO_DECLARATION;

        let zero_value = m.con_value(zero, vec![]);

        let (va, va_value) = m.generic("A", type0);
        let (vn, _) = m.generic("n", nat);
        let vec = m.declare_data("Vec", 0, vec![va], vec![vn]);
        let nil = m.declare_con(vec, "nil", vec![], vec![zero_value]);
        let (cm, cm_value) = m.generic("m", nat);
        let (cx, _) = m.generic("x", va_value);
        let tail = m.data_value(vec, vec![va_value], vec![cm_value]);
        let (cxs, _) = m.generic("xs", tail);
        let suc_m = m.con_value(suc, vec![cm_value]);
        let cons = m.declare_con(
            vec,
            "cons",
            vec![(cm, false), (cx, false), (cxs, false)],
            vec![suc_m],
        );

        let (fn_, _) = m.generic("n", nat);
        let fin = m.declare_data("Fin", 0, vec![], vec![fn_]);
        let (k, k_value) = m.generic("k", nat);
        let suc_k = m.con_value(suc, vec![k_value]);
        let fz = m.declare_con(fin, "fz", vec![(k, false)], vec![suc_k]);
        let (k, k_value) = m.generic("k", nat);
        let fin_k = m.data_value(fin, vec![], vec![k_value]);
        let (i, _) = m.generic("i", fin_k);
        let suc_k = m.con_value(suc, vec![k_value]);
        let fs = m.declare_con(fin, "fs", vec![(k, false), (i, false)], vec![suc_k]);

        let (l1, _) = m.generic("m", nat);
        let (l2, _) = m.generic("n", nat);
        let le = m.declare_data("Le", 0, vec![], vec![l1, l2]);
        let (n, n_value) = m.generic("n", nat);
        let lz = m.declare_con(le, "lz", vec![(n, false)], vec![zero_value, n_value]);
        let (lm, lm_value) = m.generic("m", nat);
        let (ln, ln_value) = m.generic("n", nat);
        let le_mn = m.data_value(le, vec![], vec![lm_value, ln_value]);
        let (lp, _) = m.generic("p", le_mn);
        let (suc_m, suc_n) = (
            m.con_value(suc, vec![lm_value]),
            m.con_value(suc, vec![ln_value]),
        );
        let ls = m.declare_con(
            le,
            "ls",
            vec![(lm, false), (ln, false), (lp, false)],
            vec![suc_m, suc_n],
        );

        Prelude {
            m,
            type0,
            nat_sort,
            nat,
            zero,
            suc,
            bool_sort,
            bool_ty,
            tt,
            ff,
            bottom,
            top_rec,
            top,
            pair,
            both,
            vec,
            nil,
            cons,
            fin,
            fz,
            fs,
            le,
            lz,
            ls,
        }
    }

    /// `zero`.
    pub fn zero_value(&mut self) -> Val {
        self.m.con_value(self.zero, vec![])
    }

    /// `suc n`.
    pub fn suc_value(&mut self, n: Val) -> Val {
        self.m.con_value(self.suc, vec![n])
    }

    /// `Vec a n`.
    pub fn vec_ty(&mut self, a: Val, n: Val) -> Val {
        self.m.data_value(self.vec, vec![a], vec![n])
    }

    /// `a × b`.
    pub fn pair_ty(&mut self, a: Val, b: Val) -> Val {
        self.m.sigma_value(vec![a, b])
    }

    /// `Both a b`.
    pub fn both_ty(&mut self, a: Val, b: Val) -> Val {
        self.m.record_value(self.both, vec![a, b])
    }
}
