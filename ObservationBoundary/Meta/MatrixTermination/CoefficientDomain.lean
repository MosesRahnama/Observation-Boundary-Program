/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.FixedDimension

set_option autoImplicit false

/-!
# Orientation in a fixed dimension is a polynomial equation over the coefficients

For a rule over a finite signature, a dimension `D` and a set `J` of strict coordinates the file gives
finitely many pairs of polynomials `P a`, `Q a` with natural coefficients. For every coefficient semiring
`R` of `FixedDimension.lean`, a matrix interpretation of dimension `D` over `R` orients the rule if and
only if some equation `P a = Q a` has a solution in `R`. The unknowns are the entries of the matrices and
vectors, and one more unknown for each inequality. Together with `FixedDimension.lean`, the orientation
problem of every fixed dimension over `R` and the problem of polynomial equations over `R` are the same
problem.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## Polynomials as lists of words -/

section Value

variable {R : Type*} [CommSemiring R] {κ κ' : Type}

theorem value_append (m : κ → R) (P Q : List (List κ)) :
    value m (P ++ Q) = value m P + value m Q := by
  unfold value
  rw [List.map_append, List.sum_append]

theorem value_one (m : κ → R) : value m [[]] = 1 := by
  simp [value]

theorem value_unknown (m : κ → R) (k : κ) : value m [[k]] = m k := by
  simp [value]

theorem value_prefix (m : κ → R) (w : List κ) (P : List (List κ)) :
    value m (P.map fun v => w ++ v) = (w.map m).prod * value m P := by
  induction P with
  | nil => exact (mul_zero _).symm
  | cons v P ih =>
    show ((w ++ v).map m).prod + value m (P.map fun v => w ++ v) =
      (w.map m).prod * ((v.map m).prod + value m P)
    rw [ih, List.map_append, List.prod_append, mul_add]

theorem value_flatMap {β : Type} (m : κ → R) (l : List β) (f : β → List (List κ)) :
    value m (l.flatMap f) = (l.map fun b => value m (f b)).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons, value_append, ih, List.map_cons, List.sum_cons]

/-- The product of two polynomials. -/
def mulP (P Q : List (List κ)) : List (List κ) := P.flatMap fun w => Q.map fun v => w ++ v

theorem value_mulP (m : κ → R) (P Q : List (List κ)) :
    value m (mulP P Q) = value m P * value m Q := by
  induction P with
  | nil => exact (zero_mul _).symm
  | cons w P ih =>
    show value m ((Q.map fun v => w ++ v) ++ mulP P Q) = ((w.map m).prod + value m P) * value m Q
    rw [value_append, value_prefix, ih, add_mul]

theorem value_rename (f : κ → κ') (m : κ' → R) (P : List (List κ)) :
    value m (P.map (List.map f)) = value (m ∘ f) P := by
  unfold value
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun w _ => ?_
  show ((w.map f).map m).prod = _
  rw [List.map_map]

end Value

/-! ## Finitely many inequalities are one equation -/

section Equation

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [CanonicallyOrderedAdd R] {κ : Type}

/-- `2 x y` is at most `x² + y²`, and the two sides are equal for `x = y` alone. -/
theorem two_mul_le (x y : R) :
    x * y + x * y ≤ x * x + y * y ∧ (x * x + y * y = x * y + x * y → x = y) := by
  have key : ∀ a b : R, a ≤ b →
      a * b + a * b ≤ a * a + b * b ∧ (a * a + b * b = a * b + a * b → a = b) := by
    intro a b hab
    obtain ⟨e, rfl⟩ := exists_add_of_le hab
    have h1 : a * a + (a + e) * (a + e) = a * (a + e) + a * (a + e) + e * e := by ring
    refine ⟨h1 ▸ le_add_of_nonneg_right (zero_le _), fun h => ?_⟩
    rw [h1] at h
    have h2 : e * e = 0 := by
      have h3 : a * (a + e) + a * (a + e) + e * e = a * (a + e) + a * (a + e) + 0 := by
        rw [h, add_zero]
      exact add_left_cancel h3
    rw [mul_self_eq_zero.1 h2, add_zero]
  rcases le_total x y with h | h
  · exact key x y h
  · obtain ⟨h1, h2⟩ := key y x h
    refine ⟨?_, fun h3 => (h2 ?_).symm⟩
    · rw [mul_comm x y, add_comm (x * x)]
      exact h1
    · rw [add_comm (y * y), h3, mul_comm x y]

/-- The two sides of one equation for a list of inequalities `A ≤ B`. Each inequality has one new unknown
`s` for the difference, and the equation is the sum of `(A + s)² + B²` on one side and of `2 (A + s) B` on
the other side. -/
def eqP : List (List (List κ) × List (List κ)) →
    List (List (κ ⊕ ℕ)) × List (List (κ ⊕ ℕ))
  | [] => ([], [])
  | q :: L =>
    (mulP (q.1.map (List.map .inl) ++ [[.inr L.length]])
          (q.1.map (List.map .inl) ++ [[.inr L.length]]) ++
        mulP (q.2.map (List.map .inl)) (q.2.map (List.map .inl)) ++ (eqP L).1,
      mulP (q.1.map (List.map .inl) ++ [[.inr L.length]]) (q.2.map (List.map .inl)) ++
        mulP (q.1.map (List.map .inl) ++ [[.inr L.length]]) (q.2.map (List.map .inl)) ++ (eqP L).2)

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem value_eqP_cons (m : κ → R) (s : ℕ → R) (q : List (List κ) × List (List κ))
    (L : List (List (List κ) × List (List κ))) :
    value (Sum.elim m s) (eqP (q :: L)).1 =
        (value m q.1 + s L.length) * (value m q.1 + s L.length) + value m q.2 * value m q.2 +
          value (Sum.elim m s) (eqP L).1 ∧
      value (Sum.elim m s) (eqP (q :: L)).2 =
        (value m q.1 + s L.length) * value m q.2 + (value m q.1 + s L.length) * value m q.2 +
          value (Sum.elim m s) (eqP L).2 := by
  have h1 : value (Sum.elim m s) (q.1.map (List.map .inl) ++ [[.inr L.length]]) =
      value m q.1 + s L.length := by
    rw [value_append, value_rename, value_unknown]
    rfl
  have h2 : value (Sum.elim m s) (q.2.map (List.map .inl)) = value m q.2 := by
    rw [value_rename]
    rfl
  constructor
  · show value _ (_ ++ _ ++ (eqP L).1) = _
    rw [value_append, value_append, value_mulP, value_mulP, h1, h2]
  · show value _ (_ ++ _ ++ (eqP L).2) = _
    rw [value_append, value_append, value_mulP, h1, h2]

theorem value_eqP_le (m : κ → R) (s : ℕ → R) (L : List (List (List κ) × List (List κ))) :
    value (Sum.elim m s) (eqP L).2 ≤ value (Sum.elim m s) (eqP L).1 := by
  induction L with
  | nil => exact le_refl _
  | cons q L ih =>
    rw [(value_eqP_cons m s q L).1, (value_eqP_cons m s q L).2]
    exact add_le_add (two_mul_le _ _).1 ih

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem value_eqP_congr (m : κ → R) {s s' : ℕ → R} (L : List (List (List κ) × List (List κ)))
    (h : ∀ n < L.length, s n = s' n) :
    value (Sum.elim m s) (eqP L).1 = value (Sum.elim m s') (eqP L).1 ∧
      value (Sum.elim m s) (eqP L).2 = value (Sum.elim m s') (eqP L).2 := by
  induction L with
  | nil => exact ⟨rfl, rfl⟩
  | cons q L ih =>
    obtain ⟨h1, h2⟩ := ih fun n hn => h n (Nat.lt_succ_of_lt hn)
    rw [(value_eqP_cons m s q L).1, (value_eqP_cons m s q L).2, (value_eqP_cons m s' q L).1,
      (value_eqP_cons m s' q L).2, h1, h2, h L.length (Nat.lt_succ_self _)]
    exact ⟨rfl, rfl⟩

/-- A list of inequalities between polynomials holds at `m` if and only if one polynomial equation
has a solution that extends `m`. -/
theorem ineqs_iff (m : κ → R) (L : List (List (List κ) × List (List κ))) :
    (∀ q ∈ L, value m q.1 ≤ value m q.2) ↔
      ∃ s : ℕ → R, value (Sum.elim m s) (eqP L).1 = value (Sum.elim m s) (eqP L).2 := by
  induction L with
  | nil => exact ⟨fun _ => ⟨0, rfl⟩, fun _ q hq => absurd hq List.not_mem_nil⟩
  | cons q L ih =>
    constructor
    · intro h
      obtain ⟨s, hs⟩ := ih.1 fun q hq => h q (List.mem_cons_of_mem _ hq)
      obtain ⟨e, he⟩ := exists_add_of_le (h q List.mem_cons_self)
      refine ⟨Function.update s L.length e, ?_⟩
      have hc := value_eqP_congr m (s := Function.update s L.length e) (s' := s) L fun n hn =>
        Function.update_of_ne (Nat.ne_of_lt hn) _ _
      rw [(value_eqP_cons m _ q L).1, (value_eqP_cons m _ q L).2, hc.1, hc.2, hs,
        Function.update_self, ← he]
    · rintro ⟨s, hs⟩
      rw [(value_eqP_cons m s q L).1, (value_eqP_cons m s q L).2] at hs
      obtain ⟨h1, h2⟩ := two_mul_le (value m q.1 + s L.length) (value m q.2)
      have h3 := value_eqP_le m s L
      have h4 : (value m q.1 + s L.length) * (value m q.1 + s L.length) +
          value m q.2 * value m q.2 = (value m q.1 + s L.length) * value m q.2 +
            (value m q.1 + s L.length) * value m q.2 := by
        refine le_antisymm ?_ h1
        by_contra hlt
        push_neg at hlt
        exact absurd hs (ne_of_gt (add_lt_add_of_lt_of_le hlt h3))
      rw [h4] at hs
      intro q' hq'
      rcases List.mem_cons.1 hq' with rfl | hq'
      · rw [← h2 h4]
        exact le_add_of_nonneg_right (zero_le _)
      · exact ih.2 ⟨s, add_left_cancel hs⟩ q' hq'

end Equation

/-! ## The orientation criterion -/

section Criterion

variable {R : Type*} [CommSemiring R] {S : Signature} {X : Type} [DecidableEq X] {D : ℕ}

/-- The variables of a term. -/
def Term.vars : Term S X → Finset X
  | .var x => {x}
  | .app _ ts => Finset.univ.biUnion fun p => (ts p).vars

theorem Interpretation.coeff_eq_zero (I : Interpretation R S D) {x : X} (t : Term S X)
    (hx : x ∉ t.vars) : I.coeff x t = 0 := by
  induction t with
  | var y =>
    have h : ¬ y = x := fun h => hx (Finset.mem_singleton.2 h.symm)
    exact if_neg h
  | app s ts ih =>
    show ∑ p, I.mat s p * I.coeff x (ts p) = 0
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [ih p fun h => hx (Finset.mem_biUnion.2 ⟨p, Finset.mem_univ p, h⟩), mul_zero]

omit [DecidableEq X] in
theorem mulVec_sum_right (M : Matrix (Fin D) (Fin D) R) (V : Finset X) (f : X → Fin D → R) :
    M *ᵥ (∑ x ∈ V, f x) = ∑ x ∈ V, M *ᵥ f x := by
  classical
  induction V using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Matrix.mulVec_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, ih]

/-- The value of a term is a sum over its variables and a constant vector. -/
theorem Interpretation.eval_eq_sum (I : Interpretation R S D) (α : X → Fin D → R) (t : Term S X)
    {V : Finset X} (hV : t.vars ⊆ V) :
    I.eval α t = (∑ x ∈ V, I.coeff x t *ᵥ α x) + I.eval 0 t := by
  induction t with
  | var y =>
    have hy : y ∈ V := hV (Finset.mem_singleton_self y)
    show α y = (∑ x ∈ V, (if y = x then (1 : Matrix (Fin D) (Fin D) R) else 0) *ᵥ α x) + 0
    rw [add_zero, Finset.sum_eq_single y]
    · rw [if_pos rfl, Matrix.one_mulVec]
    · intro x _ hx
      rw [if_neg (Ne.symm hx), Matrix.zero_mulVec]
    · exact fun h => absurd hy h
  | app s ts ih =>
    have h : ∀ p, I.mat s p *ᵥ I.eval α (ts p) =
        (∑ x ∈ V, (I.mat s p * I.coeff x (ts p)) *ᵥ α x) + I.mat s p *ᵥ I.eval 0 (ts p) := by
      intro p
      rw [ih p fun x hx => hV (Finset.mem_biUnion.2 ⟨p, Finset.mem_univ p, hx⟩), Matrix.mulVec_add,
        mulVec_sum_right]
      congr 1
      exact Finset.sum_congr rfl fun x _ => Matrix.mulVec_mulVec _ _ _
    show (∑ p, I.mat s p *ᵥ I.eval α (ts p)) + I.const s =
      (∑ x ∈ V, (∑ p, I.mat s p * I.coeff x (ts p)) *ᵥ α x) +
        ((∑ p, I.mat s p *ᵥ I.eval 0 (ts p)) + I.const s)
    rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_add_distrib, Finset.sum_comm, add_assoc]
    congr 1
    exact Finset.sum_congr rfl fun x _ => (sum_mulVec_right _ _ _).symm

variable [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R]

/-- An interpretation orients a rule if and only if it compares the matrices of every variable and
the constant vectors. -/
theorem Interpretation.orients_iff (I : Interpretation R S D) {J : Set (Fin D)} {δ : R}
    {l r : Term S X} :
    I.Orients J δ l r ↔
      (∀ x i j, I.coeff x r i j ≤ I.coeff x l i j) ∧ Above J δ (I.eval 0 l) (I.eval 0 r) := by
  refine ⟨fun h => ⟨h.coeff_le, h 0⟩, fun ⟨h1, h2⟩ α => ?_⟩
  have hs : ∀ i, (∑ x ∈ l.vars ∪ r.vars, I.coeff x r *ᵥ α x) i ≤
      (∑ x ∈ l.vars ∪ r.vars, I.coeff x l *ᵥ α x) i := by
    intro i
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_le_sum fun x _ => ?_
    show ∑ j, I.coeff x r i j * α x j ≤ ∑ j, I.coeff x l i j * α x j
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h1 x i j) (zero_le _)
  rw [I.eval_eq_sum α l Finset.subset_union_left, I.eval_eq_sum α r Finset.subset_union_right]
  refine ⟨fun i => add_le_add (hs i) (h2.1 i), ?_⟩
  obtain ⟨j, hj, h3⟩ := h2.2
  refine ⟨j, hj, ?_⟩
  rw [Pi.add_apply, Pi.add_apply, add_assoc]
  exact add_le_add (hs j) h3

end Criterion

/-! ## The entries of an interpretation as unknowns -/

section Entries

variable {R : Type*} [CommSemiring R] {S : Signature} {X : Type} [DecidableEq X] {D : ℕ}

/-- The names of the entries of the matrices and of the constant vectors. -/
abbrev Entry (S : Signature) (D : ℕ) :=
  (Σ s : S.Sym, Fin (S.arity s) × Fin D × Fin D) ⊕ (S.Sym × Fin D)

/-- The interpretation with given entries. -/
def ofEntries {R : Type*} (m : Entry S D → R) : Interpretation R S D where
  mat s p := Matrix.of fun i j => m (.inl ⟨s, p, i, j⟩)
  const s i := m (.inr (s, i))

omit [CommSemiring R] in
theorem exists_entries (I : Interpretation R S D) : ∃ m : Entry S D → R, ofEntries m = I :=
  ⟨Sum.elim (fun e => I.mat e.1 e.2.1 e.2.2.1 e.2.2.2) fun e => I.const e.1 e.2, rfl⟩

/-- The entry `(i, j)` of the matrix of the variable `x`, as a polynomial in the entries. -/
def coeffP (x : X) : Term S X → Fin D → Fin D → List (List (Entry S D))
  | .var y, i, j => if y = x ∧ i = j then [[]] else []
  | .app s ts, i, j => (List.finRange (S.arity s)).flatMap fun p => (List.finRange D).flatMap
      fun q => (coeffP x (ts p) q j).map fun v => [.inl ⟨s, p, i, q⟩] ++ v

/-- The entry `i` of the constant vector, as a polynomial in the entries. -/
def restP : Term S X → Fin D → List (List (Entry S D))
  | .var _, _ => []
  | .app s ts, i => ((List.finRange (S.arity s)).flatMap fun p => (List.finRange D).flatMap
      fun q => (restP (ts p) q).map fun v => [.inl ⟨s, p, i, q⟩] ++ v) ++ [[.inr (s, i)]]

theorem value_coeffP (m : Entry S D → R) (x : X) (t : Term S X) (i j : Fin D) :
    value m (coeffP x t i j) = (ofEntries m).coeff x t i j := by
  induction t generalizing i with
  | var y =>
    show value m (if y = x ∧ i = j then [[]] else []) =
      (if y = x then (1 : Matrix (Fin D) (Fin D) R) else 0) i j
    by_cases hy : y = x
    · by_cases hi : i = j
      · rw [if_pos ⟨hy, hi⟩, if_pos hy, hi, Matrix.one_apply_eq, value_one]
      · rw [if_neg fun h => hi h.2, if_pos hy, Matrix.one_apply_ne hi]
        rfl
    · rw [if_neg fun h => hy h.1, if_neg hy]
      rfl
  | app s ts ih =>
    show value m ((List.finRange (S.arity s)).flatMap fun p => (List.finRange D).flatMap fun q =>
      (coeffP x (ts p) q j).map fun v => [.inl ⟨s, p, i, q⟩] ++ v) =
        (∑ p, (ofEntries m).mat s p * (ofEntries m).coeff x (ts p)) i j
    rw [value_flatMap, Matrix.sum_apply, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    rw [value_flatMap, Matrix.mul_apply, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    rw [value_prefix, ih p q]
    show ([m (.inl ⟨s, p, i, q⟩)] : List R).prod * _ = _
    rw [List.prod_singleton]
    rfl

omit [DecidableEq X] in
theorem value_restP (m : Entry S D → R) (t : Term S X) (i : Fin D) :
    value m (restP t i) = (ofEntries m).eval 0 t i := by
  induction t generalizing i with
  | var y => rfl
  | app s ts ih =>
    show value m (((List.finRange (S.arity s)).flatMap fun p => (List.finRange D).flatMap fun q =>
      (restP (ts p) q).map fun v => [.inl ⟨s, p, i, q⟩] ++ v) ++ [[.inr (s, i)]]) =
        (∑ p, (ofEntries m).mat s p *ᵥ (ofEntries m).eval 0 (ts p)) i + m (.inr (s, i))
    rw [value_append, value_unknown, value_flatMap, Finset.sum_apply, Fin.sum_univ_def]
    congr 2
    refine List.map_congr_left fun p _ => ?_
    show _ = ∑ q, (ofEntries m).mat s p i q * (ofEntries m).eval 0 (ts p) q
    rw [value_flatMap, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    rw [value_prefix, ih p q]
    show ([m (.inl ⟨s, p, i, q⟩)] : List R).prod * _ = _
    rw [List.prod_singleton]
    rfl

end Entries

/-! ## Orientation is a polynomial equation -/

section Main

universe u

variable {S : Signature} {X : Type} [DecidableEq X] {D : ℕ}

/-- The inequalities of a rule for a strict coordinate `j`, step one. -/
noncomputable def ruleIneqs (l r : Term S X) (j : Fin D) :
    List (List (List (Entry S D)) × List (List (Entry S D))) :=
  ((Finset.univ : Finset ({x // x ∈ l.vars ∪ r.vars} × Fin D × Fin D)).toList.map fun e =>
      (coeffP e.1.1 r e.2.1 e.2.2, coeffP e.1.1 l e.2.1 e.2.2)) ++
    ((List.finRange D).map fun i => (restP r i, restP l i)) ++ [(restP r j ++ [[]], restP l j)]

theorem ruleIneqs_iff {R : Type u} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CanonicallyOrderedAdd R] [Archimedean R] (m : Entry S D → R) (l r : Term S X) (j : Fin D)
    {J : Set (Fin D)} (hj : j ∈ J) :
    (∀ q ∈ ruleIneqs l r j, value m q.1 ≤ value m q.2) → (ofEntries m).Orients J 1 l r := by
  intro h
  have h1 : ∀ x ∈ l.vars ∪ r.vars, ∀ i k,
      (ofEntries m).coeff x r i k ≤ (ofEntries m).coeff x l i k := by
    intro x hx i k
    have h2 := h (coeffP x r i k, coeffP x l i k) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨(⟨x, hx⟩, i, k), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)))
    rwa [value_coeffP, value_coeffP] at h2
  refine ((ofEntries m).orients_iff).2 ⟨fun x i k => ?_, fun i => ?_, j, hj, ?_⟩
  · by_cases hx : x ∈ l.vars ∪ r.vars
    · exact h1 x hx i k
    · rw [Finset.mem_union, not_or] at hx
      rw [(ofEntries m).coeff_eq_zero r hx.2, (ofEntries m).coeff_eq_zero l hx.1]
  · have h2 := h (restP r i, restP l i) (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)))
    rwa [value_restP, value_restP] at h2
  · have h2 := h (restP r j ++ [[]], restP l j)
      (List.mem_append_right _ (List.mem_singleton.2 rfl))
    rwa [value_append, value_one, value_restP, value_restP] at h2

theorem ruleIneqs_of_orients {R : Type u} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CanonicallyOrderedAdd R] [Archimedean R] (m : Entry S D → R) (l r : Term S X)
    {J : Set (Fin D)} (h : (ofEntries m).Orients J 1 l r) :
    ∃ j ∈ J, ∀ q ∈ ruleIneqs l r j, value m q.1 ≤ value m q.2 := by
  obtain ⟨h1, h2, j, hj, h3⟩ := ((ofEntries m).orients_iff).1 h
  refine ⟨j, hj, fun q hq => ?_⟩
  rcases List.mem_append.1 hq with hq | hq
  · rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨e, _, rfl⟩ := List.mem_map.1 hq
      show value m (coeffP _ r _ _) ≤ value m (coeffP _ l _ _)
      rw [value_coeffP, value_coeffP]
      exact h1 _ _ _
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hq
      show value m (restP r i) ≤ value m (restP l i)
      rw [value_restP, value_restP]
      exact h2 i
  · rw [List.mem_singleton.1 hq]
    show value m (restP r j ++ [[]]) ≤ value m (restP l j)
    rw [value_append, value_one, value_restP, value_restP]
    exact h3

/-- Weakly monotone. For every rule, every dimension `D` and every set `J` of strict coordinates
there are pairs of polynomials with natural coefficients, one for each `j` in `J`. For every coefficient
semiring `R`, a matrix interpretation of dimension `D` over `R` orients the rule with step one if and only
if one of the equations has a solution in `R`. -/
theorem orientable_iff_equation (J : Set (Fin D)) (l r : Term S X) :
    ∃ P Q : Fin D → List (List (Entry S D ⊕ ℕ)),
      ∀ (R : Type u) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
        [CanonicallyOrderedAdd R] [Archimedean R],
        (∃ I : Interpretation R S D, I.Orients J 1 l r) ↔
          ∃ j ∈ J, ∃ m : Entry S D ⊕ ℕ → R, value m (P j) = value m (Q j) := by
  refine ⟨fun j => (eqP (ruleIneqs l r j)).1, fun j => (eqP (ruleIneqs l r j)).2, ?_⟩
  intro R _ _ _ _ _
  constructor
  · rintro ⟨I, h⟩
    obtain ⟨m, rfl⟩ := exists_entries I
    obtain ⟨j, hj, h1⟩ := ruleIneqs_of_orients m l r h
    obtain ⟨s, hs⟩ := (ineqs_iff m _).1 h1
    exact ⟨j, hj, Sum.elim m s, hs⟩
  · rintro ⟨j, hj, m, hm⟩
    have h1 : m = Sum.elim (m ∘ .inl) (m ∘ .inr) := (Sum.elim_comp_inl_inr m).symm
    rw [h1] at hm
    exact ⟨ofEntries (m ∘ .inl), ruleIneqs_iff _ l r j hj ((ineqs_iff _ _).2 ⟨_, hm⟩)⟩

/-- The arguments and strict coordinates of the monotone condition. -/
abbrev Place (S : Signature) (D : ℕ) := Σ s : S.Sym, Fin (S.arity s) × Fin D

open Classical in
/-- The inequalities of the monotone condition for a choice `c` of a row for each place. -/
noncomputable def monoIneqs [Fintype S.Sym] (J : Set (Fin D)) (c : Place S D → Fin D) :
    List (List (List (Entry S D)) × List (List (Entry S D))) :=
  ((Finset.univ : Finset (Place S D)).filter fun e => e.2.2 ∈ J).toList.map fun e =>
    ([[]], [[.inl ⟨e.1, e.2.1, c e, e.2.2⟩]])

theorem mem_monoIneqs [Fintype S.Sym] {R : Type u} [CommSemiring R] [LinearOrder R]
    (m : Entry S D → R) (J : Set (Fin D)) (c : Place S D → Fin D) :
    (∀ q ∈ monoIneqs J c, value m q.1 ≤ value m q.2) ↔
      ∀ e : Place S D, e.2.2 ∈ J → 1 ≤ (ofEntries m).mat e.1 e.2.1 (c e) e.2.2 := by
  classical
  constructor
  · intro h e he
    have h1 := h ([[]], [[.inl ⟨e.1, e.2.1, c e, e.2.2⟩]]) (List.mem_map.2 ⟨e,
      Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩), rfl⟩)
    rwa [value_one, value_unknown] at h1
  · intro h q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
    show value m [[]] ≤ value m [[_]]
    rw [value_one, value_unknown]
    exact h e (Finset.mem_filter.1 (Finset.mem_toList.1 he)).2

/-- Monotone. For every rule over a finite signature, every dimension `D` and every set `J` of
strict coordinates there are finitely many pairs of polynomials with natural coefficients. For every
coefficient semiring `R`, a monotone matrix interpretation of dimension `D` over `R` orients the rule with
step one if and only if one of the equations has a solution in `R`. -/
theorem monotoneOrientable_iff_equation [Fintype S.Sym] (J : Set (Fin D)) (l r : Term S X) :
    ∃ P Q : Fin D × (Place S D → Fin D) → List (List (Entry S D ⊕ ℕ)),
      ∀ (R : Type u) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
        [CanonicallyOrderedAdd R] [Archimedean R],
        (∃ I : Interpretation R S D, I.IsMonotone J ∧ I.Orients J 1 l r) ↔
          ∃ a : Fin D × (Place S D → Fin D), (a.1 ∈ J ∧ ∀ e : Place S D, e.2.2 ∈ J → a.2 e ∈ J) ∧
            ∃ m : Entry S D ⊕ ℕ → R, value m (P a) = value m (Q a) := by
  refine ⟨fun a => (eqP (monoIneqs J a.2 ++ ruleIneqs l r a.1)).1,
    fun a => (eqP (monoIneqs J a.2 ++ ruleIneqs l r a.1)).2, ?_⟩
  intro R _ _ _ _ _
  constructor
  · rintro ⟨I, hm, h⟩
    obtain ⟨m, rfl⟩ := exists_entries I
    obtain ⟨j, hj, h1⟩ := ruleIneqs_of_orients m l r h
    have h2 : ∀ e : Place S D, ∃ k, e.2.2 ∈ J →
        k ∈ J ∧ 1 ≤ (ofEntries m).mat e.1 e.2.1 k e.2.2 := by
      intro e
      by_cases he : e.2.2 ∈ J
      · obtain ⟨k, hk, h3⟩ := hm e.1 e.2.1 e.2.2 he
        exact ⟨k, fun _ => ⟨hk, h3⟩⟩
      · exact ⟨e.2.2, fun h => absurd h he⟩
    choose c hc using h2
    obtain ⟨s, hs⟩ := (ineqs_iff m (monoIneqs J c ++ ruleIneqs l r j)).1 fun q hq => by
      rcases List.mem_append.1 hq with hq | hq
      · exact (mem_monoIneqs m J c).2 (fun e he => (hc e he).2) q hq
      · exact h1 q hq
    exact ⟨(j, c), ⟨hj, fun e he => (hc e he).1⟩, Sum.elim m s, hs⟩
  · rintro ⟨⟨j, c⟩, ⟨hj, hc⟩, m, hm⟩
    have h1 : m = Sum.elim (m ∘ .inl) (m ∘ .inr) := (Sum.elim_comp_inl_inr m).symm
    rw [h1] at hm
    have h2 := (ineqs_iff (m ∘ .inl) (monoIneqs J c ++ ruleIneqs l r j)).2 ⟨_, hm⟩
    refine ⟨ofEntries (m ∘ .inl), fun s p i hi => ⟨c ⟨s, p, i⟩, hc ⟨s, p, i⟩ hi, ?_⟩,
      ruleIneqs_iff _ l r j hj fun q hq => h2 q (List.mem_append_right _ hq)⟩
    exact (mem_monoIneqs _ J c).1 (fun q hq => h2 q (List.mem_append_left _ hq)) ⟨s, p, i⟩ hi

end Main

end ObservationBoundary.Meta.MatrixTermination
