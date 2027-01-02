/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.StringFixedReduction
import Mathlib.Algebra.MvPolynomial.Eval

set_option autoImplicit false

/-!
# One string rewriting rule and linear functions over the natural numbers

A letter `a` is interpreted by a linear function `m a * x + c a` over the natural numbers with `m a` of at
least one. For one rule `u -> v` the file gives a function that decides if some choice of the numbers `m`
and `c` lowers the value of `u` to the value of `v` for every argument. If one letter occurs more often in
`u` than in `v`, the count of this letter does it. If not, the question is one strict inequality between
two sums of products of the unknowns `m`, one product for each occurrence of a letter `a`. The products of
one word divide each other from left to right. A solution with large unknowns therefore gives a solution
in which one of them is large and the others are one, and this leads to a bound for the search.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

/-! ## Two sums of monomials along two chains -/

section Chains

variable {W : Finset (ℕ →₀ ℕ)}

/-- The value of a monomial. -/
def mon (m : ℕ → ℕ) (d : ℕ →₀ ℕ) : ℕ := d.prod fun i k => m i ^ k

theorem mon_pos {m : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k) (d : ℕ →₀ ℕ) : 1 ≤ mon m d :=
  Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ =>
    pow_ne_zero _ (Nat.one_le_iff_ne_zero.1 (hm i)))

theorem mon_add (m : ℕ → ℕ) (d e : ℕ →₀ ℕ) : mon m (d + e) = mon m d * mon m e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

/-- A proper multiple of a monomial is larger by the factor `T`, if all unknowns of the multiple are at
least `T`. -/
theorem mul_mon_le {m : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k) {T : ℕ} {d e : ℕ →₀ ℕ} (hde : d ≤ e) (hne : d ≠ e)
    (hT : ∀ k ∈ e.support, T ≤ m k) : T * mon m d ≤ mon m e := by
  obtain ⟨f, rfl⟩ : ∃ f, e = d + f := ⟨e - d, (add_tsub_cancel_of_le hde).symm⟩
  have hf : f ≠ 0 := fun h => hne (by rw [h, add_zero])
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.2 hf
  have h1 : k ∈ (d + f).support := by
    rw [Finsupp.mem_support_iff] at hk ⊢
    rw [Finsupp.add_apply]
    omega
  rw [mon_add, mul_comm]
  refine Nat.mul_le_mul_left _ ((hT k h1).trans ?_)
  have h2 : m k ^ f k ≤ mon m f :=
    Nat.le_of_dvd (mon_pos hm f) (Finset.dvd_prod_of_mem (fun i => m i ^ f i) hk)
  exact (Nat.le_self_pow (Finsupp.mem_support_iff.1 hk) _).trans h2

/-- A finite nonempty set of monomials that are pairwise comparable has a largest element. -/
theorem exists_top {P : Finset (ℕ →₀ ℕ)} (hP : P.Nonempty) (h : ∀ d ∈ P, ∀ e ∈ P, d ≤ e ∨ e ≤ d) :
    ∃ g ∈ P, ∀ d ∈ P, d ≤ g := by
  obtain ⟨g, hg⟩ := P.exists_maximal hP
  refine ⟨g, hg.1, fun d hd => ?_⟩
  rcases h d hd g hg.1 with h1 | h1
  · exact h1
  · exact hg.2 hd h1

/-- One term beats all terms on the other side. If `f d ≤ g d` outside `P`, the sum of `f` over `P` is less
than `x`, and `g` exceeds `f` by at least `x` at one place outside `P`, then the sum of `f` is less than
the sum of `g`. -/
theorem sum_lt_of_term {f g : (ℕ →₀ ℕ) → ℕ} {P : Finset (ℕ →₀ ℕ)} (hP : P ⊆ W) {x : ℕ}
    (h1 : ∀ d ∈ W \ P, f d ≤ g d) (h2 : ∑ d ∈ P, f d < x) {e : ℕ →₀ ℕ} (he : e ∈ W \ P)
    (h3 : f e + x ≤ g e) : ∑ d ∈ W, f d < ∑ d ∈ W, g d := by
  have h4 : ∑ d ∈ (W \ P).erase e, f d ≤ ∑ d ∈ (W \ P).erase e, g d :=
    Finset.sum_le_sum fun d hd => h1 d (Finset.mem_of_mem_erase hd)
  have h5 := Finset.add_sum_erase (W \ P) f he
  have h6 := Finset.add_sum_erase (W \ P) g he
  have h7 := Finset.sum_sdiff (f := f) hP
  have h8 := Finset.sum_sdiff (f := g) hP
  omega

/-- One large unknown. Two sums of monomials with natural coefficients run along two chains. All
unknowns are larger than the sum of the coefficients, and the second sum is larger. Then the second sum
is larger for an assignment that gives the value `K + 1` to at most one unknown and one to all others. -/
theorem one_large {α β : (ℕ →₀ ℕ) → ℕ} {K : ℕ}
    (hα : ∀ d ∈ W, ∀ e ∈ W, α d ≠ 0 → α e ≠ 0 → d ≤ e ∨ e ≤ d)
    (hβ : ∀ d ∈ W, ∀ e ∈ W, β d ≠ 0 → β e ≠ 0 → d ≤ e ∨ e ≤ d)
    (hαK : ∑ d ∈ W, α d ≤ K) (hβK : ∑ d ∈ W, β d ≤ K) {m : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k)
    (hT : ∀ d ∈ W, ∀ k ∈ d.support, K + 1 ≤ m k)
    (h : ∑ d ∈ W, β d * mon m d < ∑ d ∈ W, α d * mon m d) :
    ∃ m' : ℕ → ℕ, (∀ k, m' k = 1 ∨ m' k = K + 1) ∧
      ∑ d ∈ W, β d * mon m' d < ∑ d ∈ W, α d * mon m' d := by
  classical
  let Pos := W.filter fun d => β d < α d
  let Neg := W.filter fun d => α d < β d
  have hPos : ∀ d, d ∈ Pos ↔ d ∈ W ∧ β d < α d := fun d => Finset.mem_filter
  have hNeg : ∀ d, d ∈ Neg ↔ d ∈ W ∧ α d < β d := fun d => Finset.mem_filter
  have hne : Pos.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    refine absurd h (not_lt_of_ge (Finset.sum_le_sum fun d hd => Nat.mul_le_mul_right _ ?_))
    by_contra h1
    exact absurd ((hPos d).2 ⟨hd, not_le.1 h1⟩) (by rw [h0]; exact Finset.notMem_empty d)
  obtain ⟨g, hg, hgtop⟩ := exists_top hne fun d hd e he =>
    hα d ((hPos d).1 hd).1 e ((hPos e).1 he).1 (by have := ((hPos d).1 hd).2; omega)
      (by have := ((hPos e).1 he).2; omega)
  obtain ⟨hgW, hgab⟩ := (hPos g).1 hg
  -- no negative monomial is a multiple of `g`
  have hno : ∀ e ∈ Neg, ¬ g ≤ e := by
    intro e he hge
    obtain ⟨heW, heab⟩ := (hNeg e).1 he
    have hgne : g ≠ e := fun h0 => by
      rw [h0] at hgab
      omega
    have h1 : (K + 1) * mon m g ≤ mon m e := mul_mon_le hm hge hgne (hT e heW)
    have hgp := mon_pos hm g
    refine absurd h (not_lt_of_ge (le_of_lt ?_))
    refine sum_lt_of_term (W := W) (P := Pos) (Finset.filter_subset _ _) (x := mon m e)
      (fun d hd => Nat.mul_le_mul_right _ ?_) ?_ (e := e) ?_ ?_
    · rw [Finset.mem_sdiff] at hd
      by_contra h2
      exact hd.2 ((hPos d).2 ⟨hd.1, not_le.1 h2⟩)
    · have h2 : ∑ d ∈ Pos, α d * mon m d ≤ (∑ d ∈ Pos, α d) * mon m g := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun d hd => Nat.mul_le_mul_left _ ?_
        by_cases hdg : d = g
        · rw [hdg]
        · have h3 := mul_mon_le hm (T := 1) (hgtop d hd) hdg fun k _ => hm k
          rwa [one_mul] at h3
      have h3 : ∑ d ∈ Pos, α d ≤ K :=
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hαK
      have h4 : (∑ d ∈ Pos, α d) * mon m g ≤ K * mon m g := Nat.mul_le_mul_right _ h3
      rw [add_mul, one_mul] at h1
      omega
    · rw [Finset.mem_sdiff]
      exact ⟨heW, fun h2 => by have := ((hPos e).1 h2).2; omega⟩
    · have h2 : (α e + 1) * mon m e ≤ β e * mon m e := Nat.mul_le_mul_right _ heab
      rwa [add_mul, one_mul] at h2
  -- the terms outside `Neg`
  have hout : ∀ d ∈ W \ Neg, β d ≤ α d := by
    intro d hd
    rw [Finset.mem_sdiff] at hd
    by_contra h2
    exact hd.2 ((hNeg d).2 ⟨hd.1, not_le.1 h2⟩)
  have hgout : g ∈ W \ Neg := by
    rw [Finset.mem_sdiff]
    exact ⟨hgW, fun h2 => by have := ((hNeg g).1 h2).2; omega⟩
  by_cases hN : Neg.Nonempty
  · obtain ⟨e, he, hetop⟩ := exists_top hN fun d hd f hf =>
      hβ d ((hNeg d).1 hd).1 f ((hNeg f).1 hf).1 (by have := ((hNeg d).1 hd).2; omega)
        (by have := ((hNeg f).1 hf).2; omega)
    obtain ⟨z, hz⟩ : ∃ z, e z < g z := by
      by_contra h0
      push_neg at h0
      exact hno e he h0
    let m' : ℕ → ℕ := fun k => if k = z then K + 1 else 1
    have hmon : ∀ d : ℕ →₀ ℕ, mon m' d = (K + 1) ^ d z := by
      intro d
      unfold mon Finsupp.prod
      by_cases hd : z ∈ d.support
      · rw [Finset.prod_eq_single z]
        · show (if z = z then K + 1 else 1) ^ d z = _
          rw [if_pos rfl]
        · intro k _ hk
          show (if k = z then K + 1 else 1) ^ d k = 1
          rw [if_neg hk, one_pow]
        · intro h0
          exact absurd hd h0
      · rw [Finsupp.notMem_support_iff.1 hd, pow_zero]
        refine Finset.prod_eq_one fun k hk => ?_
        show (if k = z then K + 1 else 1) ^ d k = 1
        rw [if_neg (show ¬ k = z from fun h0 => hd (h0 ▸ hk)), one_pow]
    refine ⟨m', fun k => ?_, ?_⟩
    · by_cases hk : k = z
      · exact Or.inr (if_pos hk)
      · exact Or.inl (if_neg hk)
    · refine sum_lt_of_term (W := W) (P := Neg) (Finset.filter_subset _ _) (x := mon m' g)
        (fun d hd => Nat.mul_le_mul_right _ (hout d hd)) ?_ hgout ?_
      · have h2 : ∑ d ∈ Neg, β d * mon m' d ≤ (∑ d ∈ Neg, β d) * (K + 1) ^ e z := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun d hd => Nat.mul_le_mul_left _ ?_
          rw [hmon]
          exact Nat.pow_le_pow_right (Nat.succ_pos K) (hetop d hd z)
        have h3 : ∑ d ∈ Neg, β d ≤ K :=
          (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hβK
        have h4 : (∑ d ∈ Neg, β d) * (K + 1) ^ e z ≤ K * (K + 1) ^ e z := Nat.mul_le_mul_right _ h3
        have h5 : (K + 1) ^ (e z + 1) ≤ (K + 1) ^ g z := Nat.pow_le_pow_right (Nat.succ_pos K) hz
        have h6 : 0 < (K + 1) ^ e z := Nat.pow_pos (Nat.succ_pos K)
        rw [hmon]
        rw [pow_succ, mul_add, mul_one, mul_comm _ K] at h5
        omega
      · have h2 : (β g + 1) * mon m' g ≤ α g * mon m' g := Nat.mul_le_mul_right _ hgab
        rwa [add_mul, one_mul] at h2
  · refine ⟨fun _ => 1, fun k => Or.inl rfl, ?_⟩
    have hmon : ∀ d : ℕ →₀ ℕ, mon (fun _ => 1) d = 1 := fun d =>
      Finset.prod_eq_one fun k _ => one_pow _
    simp only [hmon, mul_one]
    refine Finset.sum_lt_sum (fun d hd => ?_) ⟨g, hgW, hgab⟩
    refine hout d (Finset.mem_sdiff.2 ⟨hd, fun h2 => hN ⟨d, h2⟩⟩)

end Chains

/-! ## The sum of the prefix products for one letter -/

section Prefix

/-- The sum over all places of the letter `a` in the word of the product of the numbers `m` of the letters
in front of the place. -/
def pre (m : ℕ → ℕ) (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: w => m x * pre m a w + if x = a then 1 else 0

theorem linVal_eq (m c : ℕ → ℕ) (w : List ℕ) (x : ℕ) :
    linVal m c w x = (w.map m).prod * x + linVal m c w 0 := by
  induction w with
  | nil =>
    show x = 1 * x + 0
    rw [one_mul, add_zero]
  | cons a w ih =>
    show m a * linVal m c w x + c a = (m a * (w.map m).prod) * x + (m a * linVal m c w 0 + c a)
    rw [ih]
    ring

/-- The constant of a word is the sum of the sums of prefix products, weighted by the constants. -/
theorem linVal_zero (m c : ℕ → ℕ) (w : List ℕ) {L : Finset ℕ} (hL : ∀ x ∈ w, x ∈ L) :
    linVal m c w 0 = ∑ a ∈ L, c a * pre m a w := by
  induction w with
  | nil => exact (Finset.sum_eq_zero fun a _ => mul_zero _).symm
  | cons x w ih =>
    show m x * linVal m c w 0 + c x = ∑ a ∈ L, c a * (m x * pre m a w + if x = a then 1 else 0)
    rw [ih fun y hy => hL y (List.mem_cons_of_mem _ hy), Finset.mul_sum]
    simp only [mul_add, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _) ?_
    rw [Finset.sum_eq_single x]
    · rw [if_pos rfl, mul_one]
    · intro a _ ha
      rw [if_neg (Ne.symm ha), mul_zero]
    · intro h
      exact absurd (hL x List.mem_cons_self) h

theorem pre_one (a : ℕ) (w : List ℕ) : pre (fun _ => 1) a w = w.count a := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    show 1 * pre (fun _ => 1) a w + (if x = a then 1 else 0) = _
    rw [ih, one_mul, List.count_cons]
    simp only [beq_iff_eq]

theorem pre_congr {m m' : ℕ → ℕ} (a : ℕ) {w : List ℕ} (h : ∀ x ∈ w, m x = m' x) :
    pre m a w = pre m' a w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    show m x * pre m a w + _ = m' x * pre m' a w + _
    rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem pre_le {m : ℕ → ℕ} {b : ℕ} (hb : 1 ≤ b) (a : ℕ) {w : List ℕ} (h : ∀ x ∈ w, m x ≤ b) :
    pre m a w ≤ w.length * b ^ w.length := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons x w ih =>
    have h1 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h2 : m x * pre m a w ≤ b * (w.length * b ^ w.length) :=
      Nat.mul_le_mul (h x List.mem_cons_self) h1
    have h3 : b * (w.length * b ^ w.length) = w.length * b ^ (w.length + 1) := by ring
    have h4 : 1 ≤ b ^ (w.length + 1) := Nat.one_le_pow _ _ hb
    have h5 : (if x = a then 1 else 0) ≤ 1 := by split_ifs <;> omega
    show m x * pre m a w + (if x = a then 1 else 0) ≤ (w.length + 1) * b ^ (w.length + 1)
    rw [add_mul, one_mul]
    omega

open MvPolynomial in
/-- The sum of prefix products as a polynomial in the unknowns of `R`; the other unknowns have the values
`m`. -/
noncomputable def preP (R : Finset ℕ) (m : ℕ → ℕ) (a : ℕ) : List ℕ → MvPolynomial ℕ ℕ
  | [] => 0
  | x :: w => (if x ∈ R then X x else C (m x)) * preP R m a w + if x = a then 1 else 0

theorem eval_preP (R : Finset ℕ) {m m' : ℕ → ℕ} (h : ∀ x, x ∉ R → m' x = m x) (a : ℕ) (w : List ℕ) :
    MvPolynomial.eval m' (preP R m a w) = pre m' a w := by
  induction w with
  | nil => exact map_zero _
  | cons x w ih =>
    show MvPolynomial.eval m' (_ * preP R m a w + _) = m' x * pre m' a w + _
    rw [map_add, map_mul, ih]
    refine congrArg₂ (· + ·) (congrArg (· * _) ?_) ?_
    · by_cases hx : x ∈ R
      · rw [if_pos hx, MvPolynomial.eval_X]
      · rw [if_neg hx, MvPolynomial.eval_C, h x hx]
    · by_cases hx : x = a
      · rw [if_pos hx, if_pos hx, map_one]
      · rw [if_neg hx, if_neg hx, map_zero]

/-- The monomials of the polynomial of a word contain only unknowns of `R` and are pairwise comparable. -/
theorem preP_support (R : Finset ℕ) (m : ℕ → ℕ) (a : ℕ) (w : List ℕ) :
    (∀ d ∈ (preP R m a w).support, ∀ k ∈ d.support, k ∈ R) ∧
      ∀ d ∈ (preP R m a w).support, ∀ e ∈ (preP R m a w).support, d ≤ e ∨ e ≤ d := by
  classical
  induction w with
  | nil => exact ⟨fun d hd => absurd hd (Finset.notMem_empty d), fun d hd => absurd hd (Finset.notMem_empty d)⟩
  | cons x w ih =>
    obtain ⟨ih1, ih2⟩ := ih
    let s : ℕ →₀ ℕ := if x ∈ R then Finsupp.single x 1 else 0
    have key : ∀ d ∈ (preP R m a (x :: w)).support, d = 0 ∨ ∃ d' ∈ (preP R m a w).support, d = s + d' := by
      intro d hd
      rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h1 | h1
      · right
        by_cases hx : x ∈ R
        · rw [if_pos hx, MvPolynomial.support_X_mul] at h1
          obtain ⟨d', hd', h2⟩ := Finset.mem_map.1 h1
          refine ⟨d', hd', ?_⟩
          rw [← h2]
          show _ = (if x ∈ R then Finsupp.single x 1 else 0) + d'
          rw [if_pos hx]
          rfl
        · rw [if_neg hx] at h1
          refine ⟨d, ?_, ?_⟩
          · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at h1
            exact MvPolynomial.mem_support_iff.2 fun h2 => h1 (by rw [h2, mul_zero])
          · show _ = (if x ∈ R then Finsupp.single x 1 else 0) + d
            rw [if_neg hx, zero_add]
      · left
        by_cases hx : x = a
        · rw [if_pos hx, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at h1
          by_contra h2
          exact h1 (if_neg fun h3 => h2 h3.symm)
        · rw [if_neg hx] at h1
          exact absurd h1 (Finset.notMem_empty d)
    constructor
    · intro d hd k hk
      rcases key d hd with rfl | ⟨d', hd', rfl⟩
      · exact absurd hk (Finset.notMem_empty k)
      · rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hk
        by_cases h1 : d' k = 0
        · by_cases hx : x ∈ R
          · have h2 : s = Finsupp.single x 1 := if_pos hx
            rw [h1, add_zero, h2, Finsupp.single_apply] at hk
            by_cases h3 : x = k
            · exact h3 ▸ hx
            · exact absurd (if_neg h3) hk
          · have h2 : s = 0 := if_neg hx
            rw [h1, add_zero, h2] at hk
            exact absurd rfl hk
        · exact ih1 d' hd' k (Finsupp.mem_support_iff.2 h1)
    · intro d hd e he
      rcases key d hd with rfl | ⟨d', hd', rfl⟩
      · exact Or.inl (zero_le _)
      rcases key e he with rfl | ⟨e', he', rfl⟩
      · exact Or.inr (zero_le _)
      rcases ih2 d' hd' e' he' with h1 | h1
      · exact Or.inl (add_le_add_left h1 s)
      · exact Or.inr (add_le_add_left h1 s)

end Prefix

/-! ## A bound for the search -/

section Bound

/-- The value of a sum of prefix products as a sum over monomials. -/
theorem pre_eq_sum (R : Finset ℕ) {m m' : ℕ → ℕ} (h : ∀ x, x ∉ R → m' x = m x) (a : ℕ) (w : List ℕ)
    {W : Finset (ℕ →₀ ℕ)} (hW : (preP R m a w).support ⊆ W) :
    pre m' a w = ∑ d ∈ W, (preP R m a w).coeff d * mon m' d := by
  rw [← eval_preP R h a w, MvPolynomial.eval_eq]
  exact Finset.sum_subset hW fun d _ hd => by rw [MvPolynomial.notMem_support_iff.1 hd, zero_mul]

theorem mon_congr {m m' : ℕ → ℕ} {d : ℕ →₀ ℕ} (h : ∀ k ∈ d.support, m k = m' k) : mon m d = mon m' d :=
  Finset.prod_congr rfl fun k hk => by
    show m k ^ d k = m' k ^ d k
    rw [h k hk]

/-- If all unknowns of `R` are larger than `K`, all others are at most `b`, and `K` bounds the sums of
coefficients, then a solution exists with the values one and `K + 1` on `R`. -/
theorem small_of_gap {u v : List ℕ} {a : ℕ} {R : Finset ℕ} {m : ℕ → ℕ} {b K : ℕ} (hb : 1 ≤ b)
    (hm : ∀ x, 1 ≤ m x) (hF : ∀ x, x ∉ R → m x ≤ b) (hu : u.length * b ^ u.length ≤ K)
    (hv : v.length * b ^ v.length ≤ K) (hR : ∀ x ∈ R, K + 1 ≤ m x) (h : pre m a v < pre m a u) :
    ∃ m' : ℕ → ℕ, (∀ x, x ∉ R → m' x = m x) ∧ (∀ x ∈ R, m' x = 1 ∨ m' x = K + 1) ∧
      pre m' a v < pre m' a u := by
  classical
  let W := (preP R m a u).support ∪ (preP R m a v).support
  have hWu : (preP R m a u).support ⊆ W := Finset.subset_union_left
  have hWv : (preP R m a v).support ⊆ W := Finset.subset_union_right
  have hWR : ∀ d ∈ W, ∀ k ∈ d.support, k ∈ R := by
    intro d hd
    rcases Finset.mem_union.1 hd with h1 | h1
    · exact (preP_support R m a u).1 d h1
    · exact (preP_support R m a v).1 d h1
  have hsum : ∀ w : List ℕ, (preP R m a w).support ⊆ W → w.length * b ^ w.length ≤ K →
      ∑ d ∈ W, (preP R m a w).coeff d ≤ K := by
    intro w hw hK
    let m1 : ℕ → ℕ := fun x => if x ∈ R then 1 else m x
    have h1 : pre m1 a w = ∑ d ∈ W, (preP R m a w).coeff d * mon m1 d :=
      pre_eq_sum R (fun x hx => if_neg hx) a w hw
    have h2 : ∑ d ∈ W, (preP R m a w).coeff d * mon m1 d = ∑ d ∈ W, (preP R m a w).coeff d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have h3 : mon m1 d = 1 := Finset.prod_eq_one fun k hk => by
        show (if k ∈ R then 1 else m k) ^ d k = 1
        rw [if_pos (hWR d hd k hk), one_pow]
      rw [h3, mul_one]
    rw [← h2, ← h1]
    refine (pre_le hb a fun x _ => ?_).trans hK
    show (if x ∈ R then 1 else m x) ≤ b
    split_ifs with hx
    · exact hb
    · exact hF x hx
  rw [pre_eq_sum R (fun _ _ => rfl) a u hWu, pre_eq_sum R (fun _ _ => rfl) a v hWv] at h
  obtain ⟨m2, h1, h2⟩ := one_large (W := W)
    (fun d _ e _ hd he => (preP_support R m a u).2 d (MvPolynomial.mem_support_iff.2 hd) e
      (MvPolynomial.mem_support_iff.2 he))
    (fun d _ e _ hd he => (preP_support R m a v).2 d (MvPolynomial.mem_support_iff.2 hd) e
      (MvPolynomial.mem_support_iff.2 he))
    (hsum u hWu hu) (hsum v hWv hv) hm (fun d hd k hk => hR k (hWR d hd k hk)) h
  let m' : ℕ → ℕ := fun x => if x ∈ R then m2 x else m x
  have h3 : ∀ x, x ∉ R → m' x = m x := fun x hx => if_neg hx
  have h4 : ∀ d ∈ W, mon m' d = mon m2 d := fun d hd =>
    mon_congr fun k hk => if_pos (hWR d hd k hk)
  have h5 : ∀ w : List ℕ, (preP R m a w).support ⊆ W →
      pre m' a w = ∑ d ∈ W, (preP R m a w).coeff d * mon m2 d := by
    intro w hw
    rw [pre_eq_sum R h3 a w hw]
    exact Finset.sum_congr rfl fun d hd => by rw [h4 d hd]
  refine ⟨m', h3, fun x hx => ?_, ?_⟩
  · have h6 : m' x = m2 x := if_pos hx
    rw [h6]
    exact h1 x
  · rw [h5 u hWu, h5 v hWv]
    exact h2

/-- One step of the bound. -/
def nxt (n b : ℕ) : ℕ := n * b ^ n + b + 1

/-- The bound for `k` unknowns. -/
def bdd (n : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | k + 1, b => bdd n k (nxt n b)

theorem le_nxt (n b : ℕ) : b ≤ nxt n b := by
  unfold nxt
  omega

theorem le_bdd (n k b : ℕ) : b ≤ bdd n k b := by
  induction k generalizing b with
  | zero => exact le_rfl
  | succ k ih => exact (le_nxt n b).trans (ih _)

theorem len_pow_le {l n b : ℕ} (hl : l ≤ n) (hb : 1 ≤ b) : l * b ^ l ≤ n * b ^ n :=
  Nat.mul_le_mul hl (Nat.pow_le_pow_right hb hl)

theorem small_aux {u v : List ℕ} {a n : ℕ} (hu : u.length ≤ n) (hv : v.length ≤ n) (k : ℕ) :
    ∀ (b : ℕ) (R : Finset ℕ) (m : ℕ → ℕ), R.card = k → 1 ≤ b → (∀ x, 1 ≤ m x) →
      (∀ x, x ∉ R → m x ≤ b) → pre m a v < pre m a u →
      ∃ m' : ℕ → ℕ, (∀ x, 1 ≤ m' x) ∧ (∀ x, m' x ≤ bdd n k b) ∧ (∀ x, m x = 1 → m' x = 1) ∧
        pre m' a v < pre m' a u := by
  induction k with
  | zero =>
    intro b R m hR _ hm hF h
    refine ⟨m, hm, fun x => hF x ?_, fun _ h1 => h1, h⟩
    rw [Finset.card_eq_zero.1 hR]
    exact Finset.notMem_empty x
  | succ k ih =>
    intro b R m hR hb hm hF h
    by_cases hz : ∃ z ∈ R, m z ≤ nxt n b
    · obtain ⟨z, hz, hz'⟩ := hz
      refine ih (nxt n b) (R.erase z) m (by rw [Finset.card_erase_of_mem hz, hR]; rfl)
        (hb.trans (le_nxt n b)) hm (fun x hx => ?_) h
      by_cases hxz : x = z
      · rw [hxz]
        exact hz'
      · exact (hF x fun h1 => hx (Finset.mem_erase.2 ⟨hxz, h1⟩)).trans (le_nxt n b)
    · push_neg at hz
      obtain ⟨m', h1, h2, h3⟩ := small_of_gap (K := n * b ^ n + b) hb hm hF
        ((len_pow_le hu hb).trans (Nat.le_add_right _ _))
        ((len_pow_le hv hb).trans (Nat.le_add_right _ _)) (fun x hx => (hz x hx).le) h
      have h4 := le_bdd n k (nxt n b)
      refine ⟨m', fun x => ?_, fun x => ?_, fun x hx => ?_, h3⟩
      · by_cases hxR : x ∈ R
        · rcases h2 x hxR with h5 | h5 <;> rw [h5]
          exact Nat.succ_pos _
        · rw [h1 x hxR]
          exact hm x
      · refine le_trans ?_ h4
        by_cases hxR : x ∈ R
        · rcases h2 x hxR with h5 | h5 <;> rw [h5]
          · exact hb.trans (le_nxt n b)
          · exact le_rfl
        · rw [h1 x hxR]
          exact (hF x hxR).trans (le_nxt n b)
      · by_cases hxR : x ∈ R
        · have h5 := hz x hxR
          rw [hx] at h5
          have h6 := le_nxt n b
          omega
        · rw [h1 x hxR, hx]

/-- The bound for a rule. -/
def ruleBound (ρ : List ℕ × List ℕ) : ℕ :=
  bdd (ρ.1.length + ρ.2.length) (ρ.1 ++ ρ.2).toFinset.card 1

/-- A solution of the strict inequality gives a solution below the bound, with the value one for
all other letters. -/
theorem exists_small {ρ : List ℕ × List ℕ} {a : ℕ} {m : ℕ → ℕ} (hm : ∀ x, 1 ≤ m x)
    (h : pre m a ρ.2 < pre m a ρ.1) :
    ∃ m' : ℕ → ℕ, (∀ x, 1 ≤ m' x) ∧ (∀ x, m' x ≤ ruleBound ρ) ∧ (∀ x, m x = 1 → m' x = 1) ∧
      (∀ x, x ∉ ρ.1 ++ ρ.2 → m' x = 1) ∧ pre m' a ρ.2 < pre m' a ρ.1 := by
  let m0 : ℕ → ℕ := fun x => if x ∈ ρ.1 ++ ρ.2 then m x else 1
  have h1 : ∀ w : List ℕ, (∀ x ∈ w, x ∈ ρ.1 ++ ρ.2) → pre m a w = pre m0 a w := fun w hw =>
    pre_congr a fun x hx => (if_pos (hw x hx)).symm
  rw [h1 _ fun x hx => List.mem_append_left _ hx, h1 _ fun x hx => List.mem_append_right _ hx] at h
  have h2 : ∀ x, x ∉ ρ.1 ++ ρ.2 → m0 x = 1 := fun x hx => if_neg hx
  obtain ⟨m', h3, h4, h5, h6⟩ := small_aux (n := ρ.1.length + ρ.2.length) (Nat.le_add_right _ _)
    (Nat.le_add_left _ _) _ 1 (ρ.1 ++ ρ.2).toFinset m0 rfl le_rfl
    (fun x => by
      show 1 ≤ if x ∈ ρ.1 ++ ρ.2 then m x else 1
      split_ifs
      · exact hm x
      · exact le_rfl)
    (fun x hx => (h2 x fun h7 => hx (List.mem_toFinset.2 h7)).le) h
  refine ⟨m', h3, h4, fun x hx => h5 x ?_, fun x hx => h5 x (h2 x hx), h6⟩
  show (if x ∈ ρ.1 ++ ρ.2 then m x else 1) = 1
  split_ifs
  · exact hx
  · rfl

end Bound

/-! ## The decision for one rule -/

section Decision

theorem linVal_delta (m : ℕ → ℕ) (a : ℕ) (w : List ℕ) :
    linVal m (fun x => if x = a then 1 else 0) w 0 = pre m a w := by
  induction w with
  | nil => rfl
  | cons x w ih => exact congrArg (fun n => m x * n + if x = a then 1 else 0) ih

theorem pre_eq_zero (m : ℕ → ℕ) {a : ℕ} {w : List ℕ} (h : a ∉ w) : pre m a w = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    show m x * pre m a w + (if x = a then 1 else 0) = 0
    rw [ih fun h1 => h (List.mem_cons_of_mem _ h1),
      if_neg (show ¬ x = a from fun h1 => h (h1 ▸ List.mem_cons_self)), mul_zero]

/-- If no letter occurs more often in `u` than in `v`, the product of `v` is the product of `u` times the
product over the additional letters of `v`. -/
theorem prod_diff (m : ℕ → ℕ) {u v : List ℕ} (h : ∀ x, u.count x ≤ v.count x) :
    (v.map m).prod = (u.map m).prod * ((v.diff u).map m).prod := by
  rw [← List.prod_append, ← List.map_append]
  exact ((List.subperm_append_diff_self_of_count_le fun x _ => h x).map m).prod_eq.symm

theorem prod_pos_map {m : ℕ → ℕ} (hm : ∀ x, 1 ≤ m x) (w : List ℕ) : 0 < (w.map m).prod := by
  induction w with
  | nil => exact Nat.one_pos
  | cons x w ih =>
    rw [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (hm x) ih

/-- Linear functions orient the rule `u -> v` if and only if some letter occurs more often in `u`
than in `v`, or for some positive numbers `m`, equal to one for the letters that occur more often in `v`,
some letter has a larger sum of prefix products in `u` than in `v`. -/
theorem oneRule_iff (ρ : List ℕ × List ℕ) : LinOriented [ρ] ↔
    (∃ a ∈ ρ.1, ρ.2.count a < ρ.1.count a) ∨
      ∃ m : ℕ → ℕ, (∀ x, 1 ≤ m x) ∧ (∀ x, ρ.1.count x < ρ.2.count x → m x = 1) ∧
        ∃ a ∈ ρ.1, pre m a ρ.2 < pre m a ρ.1 := by
  have left : (∃ a ∈ ρ.1, ρ.2.count a < ρ.1.count a) → LinOriented [ρ] := by
    rintro ⟨a, _, ha⟩
    refine ⟨fun _ => 1, fun x => if x = a then 1 else 0, fun _ => le_rfl, fun σ hσ x => ?_⟩
    rw [List.mem_singleton] at hσ
    subst hσ
    have h1 : ∀ w : List ℕ, (w.map fun _ => 1).prod = 1 := fun w => by
      rw [List.map_const', List.prod_replicate, one_pow]
    rw [linVal_eq, linVal_eq _ _ σ.1, linVal_delta, linVal_delta, pre_one, pre_one, h1, h1]
    omega
  constructor
  · rintro ⟨m, c, hm, h⟩
    have h0 := h ρ List.mem_cons_self
    by_cases hc : ∃ a, ρ.2.count a < ρ.1.count a
    · obtain ⟨a, ha⟩ := hc
      exact Or.inl ⟨a, List.count_pos_iff.1 (by omega), ha⟩
    push_neg at hc
    refine Or.inr ⟨m, hm, ?_, ?_⟩
    · have h1 : (ρ.2.map m).prod ≤ (ρ.1.map m).prod := by
        by_contra h2
        have h3 := h0 (linVal m c ρ.1 0)
        rw [linVal_eq, linVal_eq m c ρ.1 (linVal m c ρ.1 0)] at h3
        have h4 : ((ρ.1.map m).prod + 1) * linVal m c ρ.1 0 ≤ (ρ.2.map m).prod * linVal m c ρ.1 0 :=
          Nat.mul_le_mul_right _ (not_le.1 h2)
        rw [add_mul, one_mul] at h4
        omega
      rw [prod_diff m hc] at h1
      have h3 : ((ρ.2.diff ρ.1).map m).prod ≤ 1 := by
        refine Nat.le_of_mul_le_mul_left ?_ (prod_pos_map hm ρ.1)
        rwa [mul_one]
      intro x hx
      have h4 : x ∈ ρ.2.diff ρ.1 := List.count_pos_iff.1 (by rw [List.count_diff]; omega)
      have h5 : m x ∣ ((ρ.2.diff ρ.1).map m).prod := List.dvd_prod (List.mem_map_of_mem h4)
      exact le_antisymm ((Nat.le_of_dvd (prod_pos_map hm _) h5).trans h3) (hm x)
    · have h1 := h0 0
      rw [linVal_zero m c ρ.2 (L := (ρ.1 ++ ρ.2).toFinset) fun x hx =>
          List.mem_toFinset.2 (List.mem_append_right _ hx),
        linVal_zero m c ρ.1 (L := (ρ.1 ++ ρ.2).toFinset) fun x hx =>
          List.mem_toFinset.2 (List.mem_append_left _ hx)] at h1
      obtain ⟨a, _, ha⟩ := Finset.exists_lt_of_sum_lt h1
      have h2 := Nat.lt_of_mul_lt_mul_left ha
      refine ⟨a, ?_, h2⟩
      by_contra h3
      rw [pre_eq_zero m h3] at h2
      exact absurd h2 (Nat.not_lt_zero _)
  · rintro (h | ⟨m, hm, h1, a, _, ha⟩)
    · exact left h
    by_cases hc : ∃ a, ρ.2.count a < ρ.1.count a
    · obtain ⟨b, hb⟩ := hc
      exact left ⟨b, List.count_pos_iff.1 (by omega), hb⟩
    push_neg at hc
    refine ⟨m, fun x => if x = a then 1 else 0, hm, fun σ hσ x => ?_⟩
    rw [List.mem_singleton] at hσ
    subst hσ
    have h2 : ((σ.2.diff σ.1).map m).prod = 1 := by
      refine List.prod_eq_one fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have h3 := List.count_pos_iff.2 hz
      rw [List.count_diff] at h3
      exact h1 z (by omega)
    rw [linVal_eq, linVal_eq _ _ σ.1, linVal_delta, linVal_delta, prod_diff m hc, h2, mul_one]
    omega

/-- All assignments with values from one to `B` on the letters of a list and the value one elsewhere. -/
def assigns (B : ℕ) : List ℕ → List (ℕ → ℕ)
  | [] => [fun _ => 1]
  | x :: L => (assigns B L).flatMap fun m => (List.range B).map fun k => Function.update m x (k + 1)

theorem pos_of_assigns {B : ℕ} (L : List ℕ) : ∀ m ∈ assigns B L, ∀ x, 1 ≤ m x := by
  induction L with
  | nil =>
    intro m hm x
    rw [assigns, List.mem_singleton] at hm
    rw [hm]
  | cons y L ih =>
    intro m hm x
    obtain ⟨m', hm', h⟩ := List.mem_flatMap.1 hm
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 h
    by_cases hx : x = y
    · rw [hx, Function.update_self]
      exact Nat.succ_pos k
    · rw [Function.update_of_ne hx]
      exact ih m' hm' x

theorem mem_assigns {B : ℕ} (hB : 1 ≤ B) (L : List ℕ) : ∀ m : ℕ → ℕ, (∀ x, x ∉ L → m x = 1) →
    (∀ x, 1 ≤ m x) → (∀ x, m x ≤ B) → m ∈ assigns B L := by
  induction L with
  | nil =>
    intro m h _ _
    rw [assigns, List.mem_singleton]
    exact funext fun x => h x List.not_mem_nil
  | cons y L ih =>
    intro m h h1 h2
    refine List.mem_flatMap.2 ⟨Function.update m y 1, ih _ (fun x hx => ?_) (fun x => ?_) (fun x => ?_),
      List.mem_map.2 ⟨m y - 1, List.mem_range.2 (by have := h1 y; have := h2 y; omega), ?_⟩⟩
    · by_cases hxy : x = y
      · rw [hxy, Function.update_self]
      · rw [Function.update_of_ne hxy]
        exact h x fun h3 => (List.mem_cons.1 h3).elim hxy hx
    · by_cases hxy : x = y
      · rw [hxy, Function.update_self]
      · rw [Function.update_of_ne hxy]
        exact h1 x
    · by_cases hxy : x = y
      · rw [hxy, Function.update_self]
        exact hB
      · rw [Function.update_of_ne hxy]
        exact h2 x
    · rw [Function.update_idem, Nat.sub_add_cancel (h1 y), Function.update_eq_self]

/-- The decision for one rule: a comparison of the numbers of letters, then a finite search. -/
def decideRule (ρ : List ℕ × List ℕ) : Bool :=
  (ρ.1.any fun a => decide (ρ.2.count a < ρ.1.count a)) ||
    (assigns (ruleBound ρ) (ρ.1 ++ ρ.2)).any fun m =>
      ((ρ.1 ++ ρ.2).all fun x => decide (ρ.1.count x < ρ.2.count x → m x = 1)) &&
        ρ.1.any fun a => decide (pre m a ρ.2 < pre m a ρ.1)

/-- The function `decideRule` decides if linear functions over the natural numbers orient one
string rewriting rule. -/
theorem decide_oneRule (ρ : List ℕ × List ℕ) : decideRule ρ = true ↔ LinOriented [ρ] := by
  rw [oneRule_iff]
  unfold decideRule
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨m, hm, h1, a, ha, h2⟩
    refine ⟨m, pos_of_assigns _ m hm, fun x hx => h1 x ?_ hx, a, ha, h2⟩
    exact List.mem_append_right _ (List.count_pos_iff.1 (by omega))
  · rintro ⟨m, hm, h1, a, ha, h2⟩
    obtain ⟨m', h3, h4, h5, h6, h7⟩ := exists_small (ρ := ρ) hm h2
    exact ⟨m', mem_assigns ((h3 0).trans (h4 0)) _ m' h6 h3 h4, fun x _ hx => h5 x (h1 x hx), a, ha, h7⟩

end Decision

end ObservationBoundary.Meta.MatrixTermination
