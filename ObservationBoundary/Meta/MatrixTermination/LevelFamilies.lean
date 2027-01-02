/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelEquations
import ObservationBoundary.Meta.MatrixTermination.PositiveSolvability
import Mathlib.Algebra.MvPolynomial.Eval

set_option autoImplicit false

/-!
# The undecidable levels over the natural and the rational numbers

Each enumerable set of natural numbers `n` is the set of the numbers with a natural solution of an equation `P + n = Q`
for two fixed polynomials with natural coefficients (`natural_family`). If the integers are Diophantine in the rational
numbers, each such set also belongs to a family of equations over the nonnegative rational numbers, with the same
monomials for all `n` (`rational_family`). The representation of enumerable sets uses the compiler of register machines and
the polynomials of Cameron Freer in the folder `DPRM`.

For `d ≥ 2` and `s ≥ 1` the level over the natural numbers is complete for the enumerable sets (`nat_level_complete`). No
algorithm separates neighboring levels (`nat_neighbors`), and this is also true for a fixed alphabet and a fixed number of
rules (`nat_fixed`). The same statements for rational weights assume that the integers are Diophantine in the rational
numbers (`rat_level_complete`, `rat_neighbors`, `rat_fixed`).

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

open Nat.Partrec (Code)
open Hilbert10 (ExpTerm ExpDioph)
open Hilbert10.RegisterMachine (exists_machine_graph expDioph_accepts_regs Accepts)

/-! ## Natural solutions -/

/-- A list of `n` empty monomials has the value `n`. -/
theorem value_replicate_nil {R : Type*} [CommSemiring R] (m : ℕ → R) (n : ℕ) :
    value m (List.replicate n []) = n := by
  simp [value]

/-- An enumerable set of numbers is Diophantine. -/
theorem dioph_of_rePred {S : ℕ → Prop} (hS : REPred S) : Dioph {v : Unit → ℕ | S (v ())} := by
  have hf : Partrec fun n : ℕ => (Part.assert (S n) fun _ => Part.some ()).map (fun _ => (0 : ℕ)) :=
    hS.map (Computable.const (0 : ℕ)).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  obtain ⟨k, P, hP⟩ := exists_machine_graph c
  have em (n : ℕ) : (∃ y, Accepts P n y) ↔ S n := by
    simp only [hP, ← Part.dom_iff_mem, hc]
    simp [Part.assert]
  let t : ExpTerm (Unit ⊕ Unit) := .var (.inl ())
  let y : ExpTerm (Unit ⊕ Unit) := .var (.inr ())
  apply (expDioph_accepts_regs P t y).ex.dioph.ext
  intro v
  change (∃ w : Unit → ℕ, Accepts P (v ()) (w ())) ↔ S (v ())
  rw [← em]
  exact ⟨fun ⟨w, h⟩ => ⟨w (), h⟩, fun ⟨z, h⟩ => ⟨fun _ => z, h⟩⟩

/-- Two polynomials with natural coefficients whose difference is a given polynomial at the input `m 0 - 1`, for
`1 ≤ m 0`. The variable `b` of the given polynomial is the unknown `ι b`. -/
theorem shifted_encoding {β : Type} (ι : β → ℕ) (f : _root_.Poly (Unit ⊕ β)) :
    ∃ q : List (List ℕ) × List (List ℕ), ∀ m : ℕ → ℕ, 1 ≤ m 0 →
      ((value m q.1 : ℕ) : ℤ) - ((value m q.2 : ℕ) : ℤ) =
        f (Sum.elim (fun _ => m 0 - 1) (fun b => m (ι b))) := by
  induction f using _root_.Poly.induction with
  | H1 i =>
    cases i with
    | inl a =>
      refine ⟨([[0]], [[]]), fun m hm => ?_⟩
      simp [value, _root_.Poly.proj_apply, Nat.cast_sub hm]
    | inr b =>
      refine ⟨([[ι b]], []), fun m _ => ?_⟩
      simp [value, _root_.Poly.proj_apply]
  | H2 z =>
    refine ⟨(List.replicate z.toNat [], List.replicate (-z).toNat []), fun m _ => ?_⟩
    simp only [value_replicate_nil, _root_.Poly.const_apply, Nat.cast_id]
    omega
  | H3 f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨(a.1 ++ b.2, a.2 ++ b.1), fun m hm => ?_⟩
    rw [_root_.Poly.sub_apply, ← ha m hm, ← hb m hm]
    simp only [value_append, Nat.cast_add]
    ring
  | H4 f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨(mulP a.1 b.1 ++ mulP a.2 b.2, mulP a.1 b.2 ++ mulP a.2 b.1), fun m hm => ?_⟩
    rw [_root_.Poly.mul_apply, ← ha m hm, ← hb m hm]
    simp only [value_append, value_mulP, Nat.cast_add, Nat.cast_mul]
    ring

/-- **Natural solutions.** Each enumerable set has two polynomials `P` and `Q` such that `n` is in the set if and only
if `P + n = Q` has a solution in natural numbers. -/
theorem natural_family {S : ℕ → Prop} (hS : REPred S) : ∃ p : List (List ℕ) × List (List ℕ),
    ∀ n, S n ↔ Solvable ℕ (p.1 ++ List.replicate n [], p.2) := by
  classical
  obtain ⟨β, f, hf⟩ := dioph_of_rePred hS
  obtain ⟨T, hT⟩ := Problem28.finite_support f
  let e := Fintype.equivFin (↥T)
  let ι (b : β) : ℕ := if h : Sum.inr b ∈ T then (e ⟨.inr b, h⟩).val + 1 else 1
  obtain ⟨q, hq⟩ := shifted_encoding ι f
  have hS' : ∀ n, S n ↔ ∃ t : β → ℕ, f (Sum.elim (fun _ => n) t) = 0 := fun n => hf (fun _ => n)
  refine ⟨(mulP [[0]] (mulP q.1 q.1 ++ mulP q.2 q.2) ++ [[]],
    [[0]] ++ mulP [[0]] (mulP q.1 q.2 ++ mulP q.2 q.1)), fun n => ?_⟩
  have key : ∀ m : ℕ → ℕ,
      value m (mulP [[0]] (mulP q.1 q.1 ++ mulP q.2 q.2) ++ [[]] ++ List.replicate n []) =
        value m ([[0]] ++ mulP [[0]] (mulP q.1 q.2 ++ mulP q.2 q.1)) ↔
      (m 0 : ℤ) * (1 - (((value m q.1 : ℕ) : ℤ) - ((value m q.2 : ℕ) : ℤ)) *
        (((value m q.1 : ℕ) : ℤ) - ((value m q.2 : ℕ) : ℤ))) = (n : ℤ) + 1 := by
    intro m
    simp only [value_append, value_mulP, value_unknown, value_one, value_replicate_nil, Nat.cast_id]
    rw [← Nat.cast_inj (R := ℤ)]
    push_cast
    constructor
    · intro h
      linear_combination (-1 : ℤ) * h
    · intro h
      linear_combination (-1 : ℤ) * h
  show S n ↔ ∃ m : ℕ → ℕ,
    value m (mulP [[0]] (mulP q.1 q.1 ++ mulP q.2 q.2) ++ [[]] ++ List.replicate n []) =
      value m ([[0]] ++ mulP [[0]] (mulP q.1 q.2 ++ mulP q.2 q.1))
  simp only [key]
  constructor
  · intro hn
    obtain ⟨t, ht⟩ := (hS' n).mp hn
    let v : Unit ⊕ β → ℕ := Sum.elim (fun _ => n) t
    let m : ℕ → ℕ := fun k => match k with
      | 0 => n + 1
      | j + 1 => if hj : j < Fintype.card (↥T) then v (e.symm ⟨j, hj⟩).val else 0
    refine ⟨m, ?_⟩
    have eq : f (Sum.elim (fun _ => m 0 - 1) (fun b => m (ι b))) = f v := by
      apply hT
      rintro (a | b) ha
      · show n + 1 - 1 = n
        omega
      · show m (ι b) = t b
        have e1 : ι b = (e ⟨.inr b, ha⟩).val + 1 := dif_pos ha
        rw [e1]
        show (if hj : (e ⟨.inr b, ha⟩).val < Fintype.card (↥T) then v (e.symm ⟨_, hj⟩).val else 0) = t b
        rw [dif_pos (e ⟨.inr b, ha⟩).isLt]
        change v (e.symm (e ⟨.inr b, ha⟩)).val = t b
        rw [e.symm_apply_apply]
        rfl
    have z0 : ((value m q.1 : ℕ) : ℤ) - ((value m q.2 : ℕ) : ℤ) = 0 :=
      (hq m (show 1 ≤ n + 1 by omega)).trans (eq.trans ht)
    rw [z0]
    show ((n + 1 : ℕ) : ℤ) * (1 - 0 * 0) = (n : ℤ) + 1
    push_cast
    ring
  · rintro ⟨m, hm⟩
    have m1 : 1 ≤ m 0 := by
      rcases Nat.eq_zero_or_pos (m 0) with h | h
      · rw [h, Nat.cast_zero, zero_mul] at hm
        omega
      · exact h
    have z0 : ((value m q.1 : ℕ) : ℤ) - ((value m q.2 : ℕ) : ℤ) = 0 := by
      generalize ((value m q.1 : ℕ) : ℤ) - ((value m q.2 : ℕ) : ℤ) = z at hm ⊢
      by_contra hz
      have h1 : 0 < z * z := mul_self_pos.mpr hz
      have h2 : (m 0 : ℤ) * (1 - z * z) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by omega)
      omega
    have m0 : m 0 = n + 1 := by
      rw [z0, mul_zero, sub_zero, mul_one] at hm
      omega
    refine (hS' n).mpr ⟨fun b => m (ι b), ?_⟩
    have h := hq m m1
    have e2 : m 0 - 1 = n := by omega
    rw [e2] at h
    rw [← h]
    exact z0

/-- The integers are Diophantine in the rational numbers. -/
def IntegersDiophantine : Prop := ∃ (m : ℕ) (J : MvPolynomial (Fin (m + 1)) ℤ), ∀ t : ℚ,
  (∃ z : ℤ, (z : ℚ) = t) ↔ ∃ y : Fin m → ℚ, MvPolynomial.aeval (Fin.cons t y : Fin (m + 1) → ℚ) J = 0

/-! ## Nonnegative rational solutions -/

/-- Two polynomials with natural coefficients whose difference is the value of an integer polynomial at the point whose
coordinates are the differences of the values of given polynomials. -/
theorem aeval_encoding {σ : Type} (X Y : σ → List (List ℕ)) (J : MvPolynomial σ ℤ) :
    ∃ q : List (List ℕ) × List (List ℕ), ∀ u : ℕ → ℚ≥0,
      ((value u q.1 : ℚ≥0) : ℚ) - ((value u q.2 : ℚ≥0) : ℚ) =
        MvPolynomial.aeval (fun i => ((value u (X i) : ℚ≥0) : ℚ) - ((value u (Y i) : ℚ≥0) : ℚ)) J := by
  induction J using MvPolynomial.induction_on with
  | C z =>
    refine ⟨(List.replicate z.toNat [], List.replicate (-z).toNat []), fun u => ?_⟩
    have h : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by omega
    have h' := congrArg (Int.cast : ℤ → ℚ) h
    simp only [Int.cast_sub, Int.cast_natCast] at h'
    rw [MvPolynomial.aeval_C]
    simp only [value_replicate_nil, NNRat.coe_natCast, eq_intCast]
    exact h'
  | add a b ha hb =>
    obtain ⟨qa, ha⟩ := ha
    obtain ⟨qb, hb⟩ := hb
    refine ⟨(qa.1 ++ qb.1, qa.2 ++ qb.2), fun u => ?_⟩
    rw [map_add, ← ha u, ← hb u]
    simp only [value_append, NNRat.coe_add]
    ring
  | mul_X a i ha =>
    obtain ⟨qa, ha⟩ := ha
    refine ⟨(mulP qa.1 (X i) ++ mulP qa.2 (Y i), mulP qa.1 (Y i) ++ mulP qa.2 (X i)), fun u => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X, ← ha u]
    simp only [value_append, value_mulP, NNRat.coe_add, NNRat.coe_mul]
    ring

/-- The equation of the unknown `k`: the integer polynomial vanishes at `u k` and at further variables, each of them a
difference of two unknowns from `N` on. -/
theorem unknown_encoding {d : ℕ} (J : MvPolynomial (Fin (d + 1)) ℤ) (N k : ℕ) :
    ∃ q : List (List ℕ) × List (List ℕ), ∀ u : ℕ → ℚ≥0,
      ((value u q.1 : ℚ≥0) : ℚ) - ((value u q.2 : ℚ≥0) : ℚ) =
        MvPolynomial.aeval (Fin.cons (u k : ℚ) (fun j : Fin d =>
          (u (N + 2 * Nat.pair k j) : ℚ) - (u (N + 2 * Nat.pair k j + 1) : ℚ)) : Fin (d + 1) → ℚ) J := by
  obtain ⟨q, hq⟩ := aeval_encoding
    (Fin.cons [[k]] (fun j : Fin d => [[N + 2 * Nat.pair k j]]) : Fin (d + 1) → List (List ℕ))
    (Fin.cons [] (fun j : Fin d => [[N + 2 * Nat.pair k j + 1]]) : Fin (d + 1) → List (List ℕ)) J
  refine ⟨q, fun u => ?_⟩
  rw [hq u]
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [value]
  · simp [value]

/-- The difference of the two nonnegative parts of a rational number is the number. -/
theorem toNNRat_sub_toNNRat_neg (x : ℚ) : ((x.toNNRat : ℚ≥0) : ℚ) - (((-x).toNNRat : ℚ≥0) : ℚ) = x := by
  show max x 0 - max (-x) 0 = x
  exact max_zero_sub_max_neg_zero_eq_self x

/-- If the unknowns of a polynomial have natural values, then its value is the value at these natural numbers. -/
theorem value_natCast (m : ℕ → ℕ) (u : ℕ → ℚ≥0) (P : List (List ℕ))
    (h : ∀ w ∈ P, ∀ k ∈ w, u k = (m k : ℚ≥0)) : value u P = ((value m P : ℕ) : ℚ≥0) := by
  unfold value
  rw [Nat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun w hw => ?_
  show (w.map u).prod = (((w.map m).prod : ℕ) : ℚ≥0)
  rw [Nat.cast_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun k hk => h w hw k hk

/-- The monomials of a list of equations grow with the monomials of the equations. -/
theorem allE_mono {l l' : List (List (List ℕ) × List (List ℕ))}
    (h : ∀ e ∈ l, ∃ e' ∈ l', e.1 ⊆ e'.1 ∧ e.2 ⊆ e'.2) :
    (allE l).1 ⊆ (allE l').1 ∧ (allE l).2 ⊆ (allE l').2 := by
  have mono : ∀ {P P' Q Q' : List (List ℕ)}, P ⊆ P' → Q ⊆ Q' → mulP P Q ⊆ mulP P' Q' := by
    intro P P' Q Q' h1 h2 u hu
    obtain ⟨w, hw, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    exact List.mem_flatMap.2 ⟨w, h1 hw, List.mem_map.2 ⟨v, h2 hv, rfl⟩⟩
  constructor
  · intro u hu
    obtain ⟨e, he, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨e', he', h1, h2⟩ := h e he
    refine List.mem_flatMap.2 ⟨e', he', ?_⟩
    rcases List.mem_append.1 hu with hu | hu
    · exact List.mem_append_left _ (mono h1 h1 hu)
    · exact List.mem_append_right _ (mono h2 h2 hu)
  · intro u hu
    obtain ⟨e, he, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨e', he', h1, h2⟩ := h e he
    refine List.mem_flatMap.2 ⟨e', he', ?_⟩
    rcases List.mem_append.1 hu with hu | hu
    · exact List.mem_append_left _ (mono h1 h2 hu)
    · exact List.mem_append_right _ (mono h1 h2 hu)

/-- The words with letters depend on the set of the monomials alone. -/
theorem words_congr {p q : List (List ℕ) × List (List ℕ)} (h : ∀ w, w ∈ p.1 ++ p.2 ↔ w ∈ q.1 ++ q.2)
    (u : List ℕ) : u ∈ words p ↔ u ∈ words q := by
  unfold words
  rw [List.mem_cons, List.mem_cons, mem_once, mem_once, List.mem_flatMap, List.mem_flatMap]
  simp only [h]

/-- **Nonnegative rational solutions.** If the integers are Diophantine in the rational numbers, each enumerable set has
a computable family of equations with the same monomials and suffixes, such that `n` is in the set if and only if the
equation of `n` has a solution in nonnegative rational numbers. -/
theorem rational_family (hJ : IntegersDiophantine) {S : ℕ → Prop} (hS : REPred S) :
    ∃ P : ℕ → List (List ℕ) × List (List ℕ), Primrec P ∧ (∀ n w, w ∈ words (P n) ↔ w ∈ words (P 0)) ∧
      ∀ n, S n ↔ Solvable ℚ≥0 (P n) := by
  classical
  obtain ⟨d, J, hJ⟩ := hJ
  obtain ⟨p, hp⟩ := natural_family hS
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ w ∈ p.1 ++ p.2, ∀ k ∈ w, k < N :=
    ⟨(p.1 ++ p.2).flatten.toFinset.sup id + 1, fun w hw k hk => Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨w, hw, hk⟩)))⟩
  choose q hq using fun k => unknown_encoding J N k
  let E : ℕ → List (List (List ℕ) × List (List ℕ)) := fun n =>
    (p.1 ++ List.replicate n [], p.2) :: (List.range N).map q
  let W : List (List ℕ) := (allE (E 1)).1 ++ (allE (E 1)).2
  let P : ℕ → List (List ℕ) × List (List ℕ) := fun n => ((allE (E n)).1 ++ W, (allE (E n)).2 ++ W)
  have sub : ∀ n, (allE (E n)).1 ⊆ W ∧ (allE (E n)).2 ⊆ W := by
    intro n
    have h : (allE (E n)).1 ⊆ (allE (E 1)).1 ∧ (allE (E n)).2 ⊆ (allE (E 1)).2 := by
      refine allE_mono fun e he => ?_
      rcases List.mem_cons.1 he with rfl | he
      · refine ⟨_, List.mem_cons_self, ?_, List.Subset.refl _⟩
        intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact List.mem_append_left _ hw
        · rw [List.eq_of_mem_replicate hw]
          exact List.mem_append_right _ (List.mem_singleton.2 rfl)
      · exact ⟨e, List.mem_cons_of_mem _ he, List.Subset.refl _, List.Subset.refl _⟩
    exact ⟨fun w hw => List.mem_append_left _ (h.1 hw), fun w hw => List.mem_append_right _ (h.2 hw)⟩
  have mono : ∀ n w, w ∈ (P n).1 ++ (P n).2 ↔ w ∈ W := by
    intro n w
    show w ∈ ((allE (E n)).1 ++ W) ++ ((allE (E n)).2 ++ W) ↔ w ∈ W
    simp only [List.mem_append (s := (allE (E n)).1 ++ W), List.mem_append (s := (allE (E n)).1),
      List.mem_append (s := (allE (E n)).2)]
    constructor
    · rintro ((h | h) | (h | h))
      · exact (sub n).1 h
      · exact h
      · exact (sub n).2 h
      · exact h
    · exact fun h => Or.inl (Or.inr h)
  refine ⟨P, ?_, fun n w => words_congr (fun v => (mono n v).trans (mono 0 v).symm) w, fun n => ?_⟩
  · have hE : Primrec E := Primrec.list_cons.comp (add_primrec p) (Primrec.const _)
    have hA : Primrec fun n => allE (E n) := allE_primrec.comp hE
    exact Primrec.pair (Primrec.list_append.comp (Primrec.fst.comp hA) (Primrec.const W))
      (Primrec.list_append.comp (Primrec.snd.comp hA) (Primrec.const W))
  have hP : ∀ u : ℕ → ℚ≥0, value u (P n).1 = value u (P n).2 ↔ ∀ e ∈ E n, Holds u e := by
    intro u
    rw [← holds_allE]
    show value u ((allE (E n)).1 ++ W) = value u ((allE (E n)).2 ++ W) ↔
      value u (allE (E n)).1 = value u (allE (E n)).2
    rw [value_append u (allE (E n)).1, value_append u (allE (E n)).2]
    exact add_left_inj (value u W)
  have hk : ∀ (u : ℕ → ℚ≥0) (k : ℕ), Holds u (q k) ↔
      MvPolynomial.aeval (Fin.cons (u k : ℚ) (fun j : Fin d =>
        (u (N + 2 * Nat.pair k j) : ℚ) - (u (N + 2 * Nat.pair k j + 1) : ℚ)) : Fin (d + 1) → ℚ) J = 0 := by
    intro u k
    rw [← hq k u, sub_eq_zero, NNRat.coe_inj]
    rfl
  have hval : ∀ (u : ℕ → ℚ≥0) (m : ℕ → ℕ), (∀ k < N, u k = (m k : ℚ≥0)) →
      (Holds u (p.1 ++ List.replicate n [], p.2) ↔ value m (p.1 ++ List.replicate n []) = value m p.2) := by
    intro u m h
    have h1 : value u (p.1 ++ List.replicate n []) = ((value m (p.1 ++ List.replicate n []) : ℕ) : ℚ≥0) := by
      refine value_natCast m u _ fun w hw k hkw => h k ?_
      rcases List.mem_append.1 hw with hw | hw
      · exact hN w (List.mem_append_left _ hw) k hkw
      · rw [List.eq_of_mem_replicate hw] at hkw
        exact absurd hkw List.not_mem_nil
    have h2 : value u p.2 = ((value m p.2 : ℕ) : ℚ≥0) :=
      value_natCast m u _ fun w hw k hkw => h k (hN w (List.mem_append_right _ hw) k hkw)
    unfold Holds
    rw [h1, h2, Nat.cast_inj]
  show S n ↔ ∃ u : ℕ → ℚ≥0, value u (P n).1 = value u (P n).2
  rw [hp n]
  constructor
  · rintro ⟨m, hm⟩
    have hy : ∀ k, ∃ y : Fin d → ℚ, MvPolynomial.aeval (Fin.cons (m k : ℚ) y : Fin (d + 1) → ℚ) J = 0 :=
      fun k => (hJ (m k)).mp ⟨(m k : ℤ), Int.cast_natCast _⟩
    choose y hy using hy
    let A : ℕ → ℚ := fun t =>
      if h : (Nat.unpair t).2 < d then y (Nat.unpair t).1 ⟨(Nat.unpair t).2, h⟩ else 0
    let u : ℕ → ℚ≥0 := fun i =>
      if i < N then (m i : ℚ≥0)
      else if (i - N) % 2 = 0 then (A ((i - N) / 2)).toNNRat else (-(A ((i - N) / 2))).toNNRat
    have hu : ∀ k < N, u k = (m k : ℚ≥0) := fun k hkN => if_pos hkN
    refine ⟨u, (hP u).mpr fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact (hval u m hu).mpr hm
    · obtain ⟨k, hkr, rfl⟩ := List.mem_map.1 he
      have hkN : k < N := List.mem_range.1 hkr
      rw [hk]
      have e1 : (Fin.cons (u k : ℚ) (fun j : Fin d =>
          (u (N + 2 * Nat.pair k j) : ℚ) - (u (N + 2 * Nat.pair k j + 1) : ℚ)) : Fin (d + 1) → ℚ) =
          Fin.cons (m k : ℚ) (y k) := by
        have h0 : (u k : ℚ) = (m k : ℚ) := by rw [hu k hkN, NNRat.coe_natCast]
        rw [h0]
        refine congrArg (fun g : Fin d → ℚ => (Fin.cons (m k : ℚ) g : Fin (d + 1) → ℚ)) (funext fun j => ?_)
        have hA : A (Nat.pair k j) = y k j := by
          simp [A, Nat.unpair_pair]
        have h1 : u (N + 2 * Nat.pair k j) = (y k j).toNNRat := by
          simp only [u]
          rw [if_neg (by omega), if_pos (by omega),
            show (N + 2 * Nat.pair k j - N) / 2 = Nat.pair k j by omega, hA]
        have h2 : u (N + 2 * Nat.pair k j + 1) = (-(y k j)).toNNRat := by
          simp only [u]
          rw [if_neg (by omega), if_neg (by omega),
            show (N + 2 * Nat.pair k j + 1 - N) / 2 = Nat.pair k j by omega, hA]
        rw [h1, h2]
        exact toNNRat_sub_toNNRat_neg (y k j)
      rw [e1]
      exact hy k
  · rintro ⟨u, hu⟩
    have h := (hP u).mp hu
    have hnat : ∀ k, ∃ mk : ℕ, k < N → u k = (mk : ℚ≥0) := by
      intro k
      by_cases hkN : k < N
      · have h1 := (hk u k).mp (h (q k)
          (List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, List.mem_range.2 hkN, rfl⟩)))
        obtain ⟨z, hz⟩ := (hJ (u k)).mpr ⟨_, h1⟩
        have hz0 : 0 ≤ z := by
          have h2 : (0 : ℚ) ≤ (z : ℚ) := by
            rw [hz]
            exact NNRat.coe_nonneg _
          exact_mod_cast h2
        refine ⟨z.toNat, fun _ => NNRat.coe_inj.1 ?_⟩
        rw [← hz, NNRat.coe_natCast]
        exact_mod_cast (Int.toNat_of_nonneg hz0).symm
      · exact ⟨0, fun h => absurd h hkN⟩
    choose m hm using hnat
    exact ⟨m, (hval u m hm).mp (h _ List.mem_cons_self)⟩

/-! ## Enumerable sets -/

section Enumerable

/-- A set is enumerable if it is many-one reducible to an enumerable set. -/
theorem enumerable_of_reducible {α β : Type*} [Primcodable α] [Primcodable β] {p : α → Prop} {q : β → Prop}
    (h : p ≤₀ q) (hq : REPred q) : REPred p := by
  obtain ⟨f, hf, e⟩ := h
  exact REPred.of_eq (p := fun a => q (f a)) (Partrec.comp hq hf) fun a => (e a).symm

/-- A class is complete for the enumerable sets if it is enumerable and each enumerable set of natural numbers is many-one
reducible to it. -/
def EnumComplete {α : Type*} [Primcodable α] (C : α → Prop) : Prop :=
  REPred C ∧ ∀ S : ℕ → Prop, REPred S → S ≤₀ C

theorem EnumComplete.of_equiv {α β : Type*} [Primcodable α] [Primcodable β] {C : α → Prop} {C' : β → Prop}
    (h : EnumComplete C) (h1 : C ≤₀ C') (h2 : C' ≤₀ C) : EnumComplete C' :=
  ⟨enumerable_of_reducible h2 h.1, fun S hS => (h.2 S hS).trans h1⟩

/-- No algorithm decides a complete class. -/
theorem EnumComplete.undecidable {α : Type*} [Primcodable α] {C : α → Prop} (h : EnumComplete C) : ¬ ComputablePred C :=
  fun hC => Problem28.halts_undecidable
    (ComputablePred.computable_of_manyOneReducible (h.2 _ Problem28.halts_enumerable) hC)

/-- The value of a polynomial for the unknowns in a list. The unknowns behind the end of the list are zero. -/
def valL (l : List ℕ) (P : List (List ℕ)) : ℕ := P.foldr (fun w s => w.foldr (fun x t => l.getD x 0 * t) 1 + s) 0

theorem valL_eq (l : List ℕ) (P : List (List ℕ)) : valL l P = value (fun x => l.getD x 0) P := by
  have h : ∀ w : List ℕ, w.foldr (fun x t => l.getD x 0 * t) 1 = (w.map fun x => l.getD x 0).prod := fun w => by
    induction w with
    | nil => rfl
    | cons x w ih => rw [List.foldr_cons, ih, List.map_cons, List.prod_cons]
  unfold valL value
  induction P with
  | nil => rfl
  | cons w P ih => rw [List.foldr_cons, ih, h, List.map_cons, List.sum_cons]

theorem valL_primrec : Primrec₂ valL := by
  have g : Primrec₂ fun (a : (List ℕ × List (List ℕ)) × (List ℕ × ℕ)) (b : ℕ × ℕ) => a.1.1.getD b.1 0 * b.2 :=
    Primrec.nat_mul.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have h : Primrec₂ fun (a : List ℕ × List (List ℕ)) (b : List ℕ × ℕ) =>
      b.1.foldr (fun x t => a.1.getD x 0 * t) 1 + b.2 :=
    Primrec.nat_add.comp (Primrec.list_foldr (Primrec.fst.comp Primrec.snd) (Primrec.const 1) g)
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const 0) h

/-- The solution of an equation can be chosen as a finite list. -/
theorem solvable_nat_iff (p : List (List ℕ) × List (List ℕ)) : Solvable ℕ p ↔ ∃ l : List ℕ, valL l p.1 = valL l p.2 := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ w ∈ p.1 ++ p.2, ∀ x ∈ w, x < N :=
      ⟨(p.1 ++ p.2).flatten.toFinset.sup id + 1, fun w hw x hx => Nat.lt_succ_of_le
        (Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨w, hw, hx⟩)))⟩
    have h : ∀ P : List (List ℕ), P ⊆ p.1 ++ p.2 → valL ((List.range N).map m) P = value m P := fun P hP => by
      rw [valL_eq]
      unfold value
      congr 1
      refine List.map_congr_left fun w hw => congrArg List.prod (List.map_congr_left fun x hx => ?_)
      have hx : x < N := hN w (hP hw) x hx
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx]
      rfl
    refine ⟨(List.range N).map m, ?_⟩
    rw [h _ (List.subset_append_left _ _), h _ (List.subset_append_right _ _)]
    exact hm
  · rintro ⟨l, h⟩
    rw [valL_eq, valL_eq] at h
    exact ⟨_, h⟩

/-- The solvability of equations in natural numbers is enumerable. -/
theorem solvable_nat_enumerable : REPred (Solvable ℕ) := by
  let f : List (List ℕ) × List (List ℕ) → ℕ → Option (List ℕ) := fun p n =>
    (Encodable.decode (α := List ℕ) n).bind fun l => if valL l p.1 = valL l p.2 then some l else none
  have hf : Primrec₂ f := by
    refine Primrec.option_bind (Primrec.decode.comp Primrec.snd) ?_
    exact Primrec.ite (Primrec.eq.comp
        (valL_primrec.comp Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (valL_primrec.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  refine (Partrec.rfindOpt hf.to_comp).dom_re.of_eq fun p => ?_
  rw [Nat.rfindOpt_dom, solvable_nat_iff]
  constructor
  · rintro ⟨n, l, h⟩
    obtain ⟨l', _, h2⟩ := Option.bind_eq_some_iff.1 h
    by_cases h3 : valL l' p.1 = valL l' p.2
    · exact ⟨l', h3⟩
    · rw [if_neg h3] at h2
      exact absurd h2 (by simp)
  · rintro ⟨l, h⟩
    refine ⟨Encodable.encode l, l, ?_⟩
    show ((Encodable.decode (α := List ℕ) (Encodable.encode l)).bind _) = some l
    rw [Encodable.encodek, Option.bind_some, if_pos h]

/-- **Matiyasevich's theorem.** The solvability of equations between two polynomials with natural coefficients in natural
numbers is complete for the enumerable sets. -/
theorem solvable_nat_complete : EnumComplete (Solvable ℕ) := by
  refine ⟨solvable_nat_enumerable, fun S hS => ?_⟩
  obtain ⟨p, hp⟩ := natural_family hS
  exact ⟨fun n => (p.1 ++ List.replicate n [], p.2), (add_primrec p).to_comp, hp⟩

/-! ## Rational solutions are enumerable -/

/-- The monomials of a polynomial with new numbers for the unknowns, each of them with a power of the unknown `0`. All
monomials with at most `K` factors then have `K` factors. -/
def homog (K : ℕ) (P : List (List ℕ)) : List (List ℕ) :=
  P.map fun w => w.map (fun x => x + 2) ++ List.replicate (K - w.length) 0

/-- The unknown `0` is the common denominator. -/
theorem value_homog {m : ℕ → ℕ} {u : ℕ → ℚ≥0} {K : ℕ} : ∀ {P : List (List ℕ)}, (∀ w ∈ P, w.length ≤ K) →
    (∀ w ∈ P, ∀ x ∈ w, u x * (m 0 : ℚ≥0) = (m (x + 2) : ℚ≥0)) →
      value u P * (m 0 : ℚ≥0) ^ K = ((value m (homog K P) : ℕ) : ℚ≥0) := by
  have key : ∀ w : List ℕ, (∀ x ∈ w, u x * (m 0 : ℚ≥0) = (m (x + 2) : ℚ≥0)) →
      (w.map u).prod * (m 0 : ℚ≥0) ^ w.length = (((w.map fun x => x + 2).map m).prod : ℕ) := by
    intro w
    induction w with
    | nil => intro _; simp
    | cons x w ih =>
      intro h
      have h1 := h x List.mem_cons_self
      have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_mul]
      rw [← h1, ← h2]
      ring
  intro P
  induction P with
  | nil => intro _ _; simp [value, homog]
  | cons w P ih =>
    intro hK hu
    have h1 := ih (fun v hv => hK v (List.mem_cons_of_mem _ hv)) fun v hv => hu v (List.mem_cons_of_mem _ hv)
    have h2 := key w (hu w List.mem_cons_self)
    have h3 : (m 0 : ℚ≥0) ^ K = (m 0 : ℚ≥0) ^ w.length * (m 0 : ℚ≥0) ^ (K - w.length) := by
      rw [← pow_add, Nat.add_sub_cancel' (hK w List.mem_cons_self)]
    have h4 : value u (w :: P) = (w.map u).prod + value u P := by simp [value]
    have h5 : value m (homog K (w :: P)) =
        ((w.map fun x => x + 2).map m).prod * m 0 ^ (K - w.length) + value m (homog K P) := by
      simp [value, homog, List.prod_append]
    rw [h4, h5, add_mul, h1, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ← h2, h3, mul_assoc]

theorem homog_primrec : Primrec₂ homog := by
  have h1 : Primrec₂ fun (_ : (ℕ × List (List ℕ)) × List ℕ) (x : ℕ) => x + 2 :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const 2)
  have h2 : Primrec fun a : (ℕ × List (List ℕ)) × List ℕ => a.1.1 - a.2.length :=
    Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
  have h3 : Primrec fun a : (ℕ × List (List ℕ)) × List ℕ => List.replicate (a.1.1 - a.2.length) 0 := by
    refine (Primrec.list_map (Primrec.list_range.comp h2) (Primrec.const 0).to₂).of_eq fun a => ?_
    rw [List.map_const', List.length_range]
  exact Primrec.list_map Primrec.snd (Primrec.list_append.comp (Primrec.list_map Primrec.snd h1) h3).to₂

/-- The solvability of equations in nonnegative rational numbers is reducible to the solvability of equations in natural
numbers. -/
theorem rational_reduces : Red ℕ (Solvable ℚ≥0) := by
  let K : List (List ℕ) × List (List ℕ) → ℕ := fun p => (p.1 ++ p.2).flatten.length
  have hK : ∀ p : List (List ℕ) × List (List ℕ), ∀ w ∈ p.1 ++ p.2, w.length ≤ K p := fun p w hw =>
    (List.sublist_flatten_of_mem hw).length_le
  let F : List (List ℕ) × List (List ℕ) → List (List ℕ) × List (List ℕ) := fun p =>
    allE [(homog (K p) p.1, homog (K p) p.2), ([[0]], [[], [1]])]
  have hKp : Primrec K := Primrec.list_length.comp (Primrec.list_flatten.comp (Primrec.list_append.comp Primrec.fst Primrec.snd))
  have hF : Primrec F := by
    refine allE_primrec.comp (Primrec.list_cons.comp ?_ (Primrec.const _))
    exact Primrec.pair (homog_primrec.comp hKp Primrec.fst) (homog_primrec.comp hKp Primrec.snd)
  refine ⟨F, hF, fun p => ?_⟩
  have hF2 : ∀ m : ℕ → ℕ, Holds m (F p) ↔
      value m (homog (K p) p.1) = value m (homog (K p) p.2) ∧ m 0 = 1 + m 1 := fun m => by
    rw [holds_allE]
    simp [Holds, value]
  simp only [hF2]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ w ∈ p.1 ++ p.2, ∀ x ∈ w, x < N :=
      ⟨(p.1 ++ p.2).flatten.toFinset.sup id + 1, fun w hw x hx => Nat.lt_succ_of_le
        (Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨w, hw, hx⟩)))⟩
    let b : ℕ := ∏ x ∈ Finset.range N, (u x).den
    have hb : 0 < b := Finset.prod_pos fun x _ => (u x).den_pos
    have hx : ∀ x < N, u x * (b : ℚ≥0) = ((u x).num * (b / (u x).den) : ℕ) := fun x hx => by
      have h1 : (u x).den ∣ b := Finset.dvd_prod_of_mem (fun x => (u x).den) (Finset.mem_range.2 hx)
      obtain ⟨c, hc⟩ := h1
      rw [hc, Nat.mul_div_cancel_left _ (u x).den_pos, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
      congr 1
      exact NNRat.mul_den_eq_num (u x)
    let m : ℕ → ℕ := fun k => match k with
      | 0 => b
      | 1 => b - 1
      | x + 2 => (u x).num * (b / (u x).den)
    have hm : ∀ P : List (List ℕ), P ⊆ p.1 ++ p.2 →
        value u P * (b : ℚ≥0) ^ K p = ((value m (homog (K p) P) : ℕ) : ℚ≥0) := fun P hP =>
      value_homog (m := m) (fun w hw => hK p w (hP hw)) fun w hw x hxw => hx x (hN w (hP hw) x hxw)
    refine ⟨m, ?_, ?_⟩
    · have h1 := hm p.1 (List.subset_append_left _ _)
      have h2 := hm p.2 (List.subset_append_right _ _)
      rw [show value u p.1 = value u p.2 from hu, h2] at h1
      exact Nat.cast_injective h1.symm
    · show b = 1 + (b - 1)
      omega
  · rintro ⟨m, h1, h2⟩
    have h0 : (m 0 : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hm : ∀ P : List (List ℕ), P ⊆ p.1 ++ p.2 →
        value (fun x => (m (x + 2) : ℚ≥0) / (m 0 : ℚ≥0)) P * (m 0 : ℚ≥0) ^ K p =
          ((value m (homog (K p) P) : ℕ) : ℚ≥0) := fun P hP =>
      value_homog (fun w hw => hK p w (hP hw)) fun w _ x _ => div_mul_cancel₀ _ h0
    refine ⟨fun x => (m (x + 2) : ℚ≥0) / (m 0 : ℚ≥0), ?_⟩
    have h3 := hm p.1 (List.subset_append_left _ _)
    rw [h1, ← hm p.2 (List.subset_append_right _ _)] at h3
    exact mul_right_cancel₀ (pow_ne_zero _ h0) h3

/-- **Rational solutions.** If the integers are Diophantine in the rational numbers, the solvability of equations between two
polynomials with natural coefficients in nonnegative rational numbers is complete for the enumerable sets. -/
theorem solvable_rat_complete (hJ : IntegersDiophantine) : EnumComplete (Solvable ℚ≥0) := by
  refine ⟨enumerable_of_reducible rational_reduces.manyOne solvable_nat_enumerable, fun S hS => ?_⟩
  obtain ⟨P, hP, _, h⟩ := rational_family hJ hS
  exact ⟨P, hP.to_comp, h⟩

end Enumerable

/-! ## The undecidable levels -/

section Undecidable

/-- The pairs with a proof with `d` states and `s` steps over `R`. -/
def Level (R : Type*) [CommSemiring R] [LinearOrder R] (d s : ℕ) (q : List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) :
    Prop := Steps R d s q.1 q.2

/-- **Natural weights.** For each `d` from two on and each `s` from one on, the systems with a proof with `d` states and `s`
steps are complete for the enumerable sets, and so are the pairs. -/
theorem nat_level_complete {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    EnumComplete (fun X : List (List ℕ × List ℕ) => Steps ℕ d s X []) ∧ EnumComplete (Level ℕ d s) :=
  ⟨solvable_nat_complete.of_equiv (systems_equiv hd hs).1 (systems_equiv hd hs).2,
    solvable_nat_complete.of_equiv (steps_equiv hd hs).1 (steps_equiv hd hs).2⟩

/-- **Rational weights.** The same is true for nonnegative rational weights if the integers are Diophantine in the rational
numbers. -/
theorem rat_level_complete (hJ : IntegersDiophantine) {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    EnumComplete (fun X : List (List ℕ × List ℕ) => Steps ℚ≥0 d s X []) ∧ EnumComplete (Level ℚ≥0 d s) :=
  ⟨(solvable_rat_complete hJ).of_equiv (systems_equiv hd hs).1 (systems_equiv hd hs).2,
    (solvable_rat_complete hJ).of_equiv (steps_equiv hd hs).1 (steps_equiv hd hs).2⟩

/-- **Neighboring levels over the natural numbers.** Let `d ≥ 2`. No algorithm separates the systems in `M(ℕ, d)` from the
systems in `M(ℕ, d + 1)` without any proof with `d` states. For each `s ≥ 1` no algorithm decides for the systems in
`M(ℕ, d + 1)` if they have a proof with `d` states and `s` steps. -/
theorem nat_neighbors {d : ℕ} (hd : 2 ≤ d) :
    (¬ ∃ f : List (List ℕ × List ℕ) →. Bool, Partrec f ∧ Separates ℕ d (fun _ => True) f) ∧
    ∀ s, 1 ≤ s → ¬ ∃ f : List (List ℕ × List ℕ) →. Bool, Partrec f ∧
      ∀ X, True → Step ℕ (d + 1) X [] → ∃ b ∈ f X, (b = true ↔ Steps ℕ d s X []) :=
  have h := not_separable ℕ solvable_nat_complete.undecidable hd
  ⟨h, fun _ hs => not_decides hs h⟩

/-- **Neighboring levels over the rational numbers.** -/
theorem rat_neighbors (hJ : IntegersDiophantine) {d : ℕ} (hd : 2 ≤ d) :
    (¬ ∃ f : List (List ℕ × List ℕ) →. Bool, Partrec f ∧ Separates ℚ≥0 d (fun _ => True) f) ∧
    ∀ s, 1 ≤ s → ¬ ∃ f : List (List ℕ × List ℕ) →. Bool, Partrec f ∧
      ∀ X, True → Step ℕ (d + 1) X [] → ∃ b ∈ f X, (b = true ↔ Steps ℚ≥0 d s X []) :=
  have h := not_separable ℚ≥0 (solvable_rat_complete hJ).undecidable hd
  ⟨h, fun _ hs => not_decides hs h⟩

/-- There are a number `K` and a finite alphabet `L` such that both statements on neighboring levels are true for the systems
with at most `K` rules over `L`. -/
def FixedUndecidable (R : Type*) [CommSemiring R] [LinearOrder R] (d : ℕ) : Prop := ∃ (K : ℕ) (L : List ℕ),
  (¬ ∃ f : List (List ℕ × List ℕ) →. Bool, Partrec f ∧
    Separates R d (fun X => X.length ≤ K ∧ ∀ ρ ∈ X, ∀ a ∈ ρ.1 ++ ρ.2, a ∈ L) f) ∧
  ∀ s, 1 ≤ s → ¬ ∃ f : List (List ℕ × List ℕ) →. Bool, Partrec f ∧
    ∀ X, (X.length ≤ K ∧ ∀ ρ ∈ X, ∀ a ∈ ρ.1 ++ ρ.2, a ∈ L) → Step ℕ (d + 1) X [] →
      ∃ b ∈ f X, (b = true ↔ Steps R d s X [])

/-- **A fixed number of rules and letters over the natural numbers.** -/
theorem nat_fixed {d : ℕ} (hd : 2 ≤ d) : FixedUndecidable ℕ d := by
  obtain ⟨p, hp⟩ := natural_family Problem28.halts_enumerable
  obtain ⟨K, L, h⟩ := not_separable_fixed ℕ (fun n => (p.1 ++ List.replicate n [], p.2)) (add_primrec p).to_comp
    (fun n w => by rw [words_add, words_add]) (fun h => Problem28.halts_undecidable
      ((funext fun n => propext (hp n)) ▸ h)) hd
  exact ⟨K, L, h, fun _ hs => not_decides hs h⟩

/-- **A fixed number of rules and letters over the rational numbers.** -/
theorem rat_fixed (hJ : IntegersDiophantine) {d : ℕ} (hd : 2 ≤ d) : FixedUndecidable ℚ≥0 d := by
  obtain ⟨P, h1, h2, h3⟩ := rational_family hJ Problem28.halts_enumerable
  obtain ⟨K, L, h⟩ := not_separable_fixed ℚ≥0 P h1.to_comp h2 (fun h => Problem28.halts_undecidable
    ((funext fun n => propext (h3 n)) ▸ h)) hd
  exact ⟨K, L, h, fun _ hs => not_decides hs h⟩

end Undecidable

end ObservationBoundary.Meta.MatrixTermination.Levels
