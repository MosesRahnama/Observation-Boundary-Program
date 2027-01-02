/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.OneRuleFractions
import Mathlib.Algebra.Polynomial.Taylor

set_option autoImplicit false

/-!
# One string rewriting rule and polynomials over the rational and the real numbers

A letter is interpreted by a polynomial over an ordered field that keeps nonnegative numbers and is strictly
monotone for the order `x + δ ≤ y`. Such polynomials orient one rule `u -> v` if and only if linear functions
over the field orient it or the rule has a tie. The numbers of a tie are positive natural numbers. So the
rational and the real numbers orient the same rules, and they orient each rule that polynomials over the
natural numbers orient. One rule separates the rational numbers from the natural numbers.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Polynomial

/-! ## Functions on the nonnegative part of an ordered field -/

section Values

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The value of a word, if each letter is a function on the field. -/
def kval (f : ℕ → K → K) : List ℕ → K → K
  | [], x => x
  | a :: w, x => f a (kval f w x)

/-- A function that keeps nonnegative numbers and is strictly monotone for the order `x + δ ≤ y`. -/
def KMono (δ : K) (g : K → K) : Prop :=
  (∀ x, 0 ≤ x → 0 ≤ g x) ∧ ∀ x y, 0 ≤ x → x + δ ≤ y → g x + δ ≤ g y

variable {δ : K} {f : ℕ → K → K}

omit [IsStrictOrderedRing K] in
theorem kval_nonneg (hf : ∀ a, KMono δ (f a)) (w : List ℕ) {x : K} (hx : 0 ≤ x) : 0 ≤ kval f w x := by
  induction w with
  | nil => exact hx
  | cons a w ih => exact (hf a).1 _ ih

theorem KMono.iter {g : K → K} (hδ : 0 < δ) (hg : KMono δ g) {x : K} (hx : 0 ≤ x) (n : ℕ) :
    ∀ y, x + ((n : K) + 1) * δ ≤ y → g x + ((n : K) + 1) * δ ≤ g y := by
  induction n with
  | zero =>
    intro y hy
    rw [Nat.cast_zero, zero_add, one_mul] at hy ⊢
    exact hg.2 x y hx hy
  | succ n ih =>
    intro y hy
    rw [Nat.cast_add, Nat.cast_one] at hy ⊢
    have h0 : 0 ≤ ((n : K) + 1) * δ := mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hδ.le
    have h1 := ih (y - δ) (by linarith)
    have h2 := hg.2 (y - δ) y (by linarith) (by linarith)
    linarith

theorem KMono.sub_le [Archimedean K] {g : K → K} (hδ : 0 < δ) (hg : KMono δ g) {x : K} (hx : 0 ≤ x) :
    x - δ ≤ g x := by
  have key : ∀ (n : ℕ) (x : K), 0 ≤ x → x ≤ n * δ → x - δ ≤ g x := by
    intro n
    induction n with
    | zero =>
      intro x hx h
      rw [Nat.cast_zero, zero_mul] at h
      have := hg.1 x hx
      linarith
    | succ n ih =>
      intro x hx h
      rw [Nat.cast_add, Nat.cast_one] at h
      by_cases h1 : x < δ
      · have := hg.1 x hx
        linarith
      · have h2 : 0 ≤ x - δ := sub_nonneg.2 (not_lt.1 h1)
        have h3 := ih (x - δ) h2 (by linarith)
        have h4 := hg.2 (x - δ) x h2 (by linarith)
        linarith
  obtain ⟨n, hn⟩ := Archimedean.arch x hδ
  rw [nsmul_eq_mul] at hn
  exact key n x hx hn

theorem le_kval [Archimedean K] (hδ : 0 < δ) (hf : ∀ a, KMono δ (f a)) (w : List ℕ) {x : K} (hx : 0 ≤ x) :
    x - w.length * δ ≤ kval f w x := by
  induction w with
  | nil =>
    show x - ((0 : ℕ) : K) * δ ≤ x
    rw [Nat.cast_zero, zero_mul, sub_zero]
  | cons a w ih =>
    have h := (hf a).sub_le hδ (kval_nonneg hf w hx)
    show x - ((w.length + 1 : ℕ) : K) * δ ≤ f a (kval f w x)
    rw [Nat.cast_add, Nat.cast_one]
    linarith

/-- The difference of `G` and `F` exceeds every bound for large arguments. -/
def KFar (F G : K → K) : Prop := ∀ B : K, ∃ X, ∀ x, X ≤ x → F x + B ≤ G x

variable {F G : K → K}

theorem KFar.comp [Archimedean K] {h : K → K} (hδ : 0 < δ) (hh : KMono δ h) (hF : ∀ x, 0 ≤ x → 0 ≤ F x)
    (d : KFar F G) : KFar (fun x => h (F x)) fun x => h (G x) := fun B => by
  obtain ⟨n, hn⟩ := Archimedean.arch B hδ
  obtain ⟨X, hX⟩ := d (((n : K) + 1) * δ)
  refine ⟨max X 0, fun x hx => ?_⟩
  have h1 := hh.iter hδ (hF x (le_of_max_le_right hx)) n (G x) (hX x (le_of_max_le_left hx))
  rw [nsmul_eq_mul] at hn
  show h (F x) + B ≤ h (G x)
  linarith

theorem KFar.mul {k : K → K} (hk : ∀ x, 1 ≤ x → 1 ≤ k x) (d : KFar F G) :
    KFar (fun x => k x * F x) fun x => k x * G x := fun B => by
  obtain ⟨X, hX⟩ := d |B|
  refine ⟨max X 1, fun x hx => ?_⟩
  have h1 := hX x (le_of_max_le_left hx)
  have h2 := hk x (le_of_max_le_right hx)
  have h3 : k x * (F x + |B|) ≤ k x * G x := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans h2)
  have h4 : |B| ≤ k x * |B| := le_mul_of_one_le_left (abs_nonneg B) h2
  have h5 := le_abs_self B
  show k x * F x + B ≤ k x * G x
  rw [mul_add] at h3
  linarith

theorem KFar.add_left (d : KFar F G) (e : K) : KFar (fun x => F x + e) G := fun B => by
  obtain ⟨X, hX⟩ := d (e + B)
  refine ⟨X, fun x hx => ?_⟩
  have := hX x hx
  show F x + e + B ≤ G x
  linarith

theorem KFar.add_right (d : KFar F G) (e : K) : KFar F fun x => G x + e := fun B => by
  obtain ⟨X, hX⟩ := d (B - e)
  refine ⟨X, fun x hx => ?_⟩
  have := hX x hx
  show F x + B ≤ G x + e
  linarith

omit [IsStrictOrderedRing K] in
/-- One step with a function of unbounded increments. -/
theorem kfar_of_big {h : K → K} {t : K} (hb : ∀ B, ∃ Y, ∀ y, Y ≤ y → h y + B ≤ h (y + t))
    (hF : ∀ Y, ∃ X, ∀ x, X ≤ x → Y ≤ F x) (hG : ∀ x, 0 ≤ x → G x = F x + t) :
    KFar (fun x => h (F x)) fun x => h (G x) := fun B => by
  obtain ⟨Y, hY⟩ := hb B
  obtain ⟨X, hX⟩ := hF Y
  refine ⟨max X 0, fun x hx => ?_⟩
  show h (F x) + B ≤ h (G x)
  rw [hG x (le_of_max_le_right hx)]
  exact hY _ (hX x (le_of_max_le_left hx))

theorem kfar_mul_self {t : K} (ht : 0 < t) (hG : ∀ x, G x = F x + t) :
    KFar (fun x => x * F x) fun x => x * G x := fun B => ⟨B / t, fun x hx => by
  show x * F x + B ≤ x * G x
  rw [hG, mul_add]
  have := (div_le_iff₀ ht).1 hx
  linarith⟩

/-- The three possible states for two words with the same letters outside `A`: a constant difference, or an
unbounded difference in one of the two directions. The same state holds for the values of the words and for
the values of the linear functions with the numbers `k M`. -/
theorem kshift_states [Archimedean K] {A : ℕ → Prop} {k : K → ℕ → K} {e g : ℕ → K} (hδ : 0 < δ)
    (hf : ∀ a, KMono δ (f a)) (hA : ∀ a, A a → ∀ y, f a y = y + e a) (hkA : ∀ M a, A a → k M a = 1)
    (hz : ∀ z, ¬ A z → (∃ c b, 1 ≤ c ∧ (∀ y, f z y = c * y + b) ∧ ∀ M, k M z = c) ∨
      ((∀ t, 0 < t → ∀ B, ∃ Y, ∀ y, Y ≤ y → f z y + B ≤ f z (y + t)) ∧ ∀ M, k M z = M))
    (hg : ∀ a, A a → g a = e a) (hg0 : ∀ z, ¬ A z → g z = 0) {u v : List ℕ} (h : Al A u v) :
    (∃ t : K, (∀ x, 0 ≤ x → kval f v x = kval f u x + t) ∧
      ∀ M, qVal (k M) g v 0 = qVal (k M) g u 0 + t) ∨
    (KFar (kval f u) (kval f v) ∧ KFar (fun M => qVal (k M) g u 0) fun M => qVal (k M) g v 0) ∨
    (KFar (kval f v) (kval f u) ∧ KFar (fun M => qVal (k M) g v 0) fun M => qVal (k M) g u 0) := by
  have e1 : ∀ a, A a → ∀ w : List ℕ, kval f (a :: w) = fun x => kval f w x + e a := fun a ha w =>
    funext fun x => hA a ha _
  have e2 : ∀ a, A a → ∀ (w : List ℕ) M, qVal (k M) g (a :: w) 0 = qVal (k M) g w 0 + e a := fun a ha w M => by
    show k M a * qVal (k M) g w 0 + g a = _
    rw [hkA M a ha, one_mul, hg a ha]
  have e3 : ∀ a, A a → ∀ w : List ℕ, (fun M => qVal (k M) g (a :: w) 0) = fun M => qVal (k M) g w 0 + e a :=
    fun a ha w => funext fun M => e2 a ha w M
  have e4 : ∀ z, ¬ A z → ∀ (w : List ℕ) M, qVal (k M) g (z :: w) 0 = k M z * qVal (k M) g w 0 :=
    fun z hz w M => by
    show k M z * qVal (k M) g w 0 + g z = _
    rw [hg0 z hz, add_zero]
  have large : ∀ (w : List ℕ) (Y : K), ∃ X, ∀ x, X ≤ x → Y ≤ kval f w x := fun w Y =>
    ⟨max (Y + w.length * δ) 0, fun x hx => by
      have h1 := le_kval hδ hf w (le_of_max_le_right hx)
      have h2 := le_of_max_le_left hx
      linarith⟩
  induction h with
  | nil => exact Or.inl ⟨0, fun x _ => (add_zero x).symm, fun M => (add_zero _).symm⟩
  | @left a u v ha _ ih =>
    rcases ih with ⟨t, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨t - e a, fun x hx => ?_, fun M => ?_⟩
      · rw [e1 a ha u, h1 x hx]
        ring
      · rw [e2 a ha u, h2 M]
        ring
    · rw [e1 a ha u, e3 a ha u]
      exact Or.inr (Or.inl ⟨h1.add_left _, h2.add_left _⟩)
    · rw [e1 a ha u, e3 a ha u]
      exact Or.inr (Or.inr ⟨h1.add_right _, h2.add_right _⟩)
  | @right a u v ha _ ih =>
    rcases ih with ⟨t, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨t + e a, fun x hx => ?_, fun M => ?_⟩
      · rw [e1 a ha v]
        show kval f v x + e a = _
        rw [h1 x hx]
        ring
      · rw [e2 a ha v, h2 M]
        ring
    · rw [e1 a ha v, e3 a ha v]
      exact Or.inr (Or.inl ⟨h1.add_right _, h2.add_right _⟩)
    · rw [e1 a ha v, e3 a ha v]
      exact Or.inr (Or.inr ⟨h1.add_left _, h2.add_left _⟩)
  | @both z u v hzA _ ih =>
    rcases hz z hzA with ⟨c, b, hc, h3, h4⟩ | ⟨h3, h4⟩
    · have h5 : ∀ w : List ℕ, (fun M => qVal (k M) g (z :: w) 0) = fun M => k M z * qVal (k M) g w 0 :=
        fun w => funext fun M => e4 z hzA w M
      rcases ih with ⟨t, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨c * t, fun x hx => ?_, fun M => ?_⟩
        · show f z (kval f v x) = f z (kval f u x) + c * t
          rw [h3, h3, h1 x hx]
          ring
        · rw [e4 z hzA, e4 z hzA, h4, h2 M]
          ring
      · rw [h5 u, h5 v]
        exact Or.inr (Or.inl ⟨h1.comp hδ (hf z) fun x hx => kval_nonneg hf u hx,
          h2.mul fun M _ => (h4 M).symm ▸ hc⟩)
      · rw [h5 u, h5 v]
        exact Or.inr (Or.inr ⟨h1.comp hδ (hf z) fun x hx => kval_nonneg hf v hx,
          h2.mul fun M _ => (h4 M).symm ▸ hc⟩)
    · have h6 : ∀ w : List ℕ, (fun M => qVal (k M) g (z :: w) 0) = fun M => M * qVal (k M) g w 0 :=
        fun w => funext fun M => by rw [e4 z hzA, h4]
      rcases ih with ⟨t, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases lt_trichotomy t 0 with ht | rfl | ht
        · rw [h6 u, h6 v]
          refine Or.inr (Or.inr ⟨kfar_of_big (h3 (-t) (neg_pos.2 ht)) (large v) fun x hx => ?_,
            kfar_mul_self (neg_pos.2 ht) fun M => ?_⟩)
          · rw [h1 x hx]
            ring
          · rw [h2 M]
            ring
        · refine Or.inl ⟨0, fun x hx => ?_, fun M => ?_⟩
          · show f z (kval f v x) = f z (kval f u x) + 0
            rw [h1 x hx, add_zero, add_zero]
          · rw [e4 z hzA, e4 z hzA, h2 M, add_zero, add_zero]
        · rw [h6 u, h6 v]
          exact Or.inr (Or.inl ⟨kfar_of_big (h3 t ht) (large u) h1, kfar_mul_self ht h2⟩)
      · rw [h6 u, h6 v]
        exact Or.inr (Or.inl ⟨h1.comp hδ (hf z) fun x hx => kval_nonneg hf u hx, h2.mul fun M hM => hM⟩)
      · rw [h6 u, h6 v]
        exact Or.inr (Or.inr ⟨h1.comp hδ (hf z) fun x hx => kval_nonneg hf v hx, h2.mul fun M hM => hM⟩)

end Values

/-! ## Strictly monotone polynomials over the field -/

section KPolynomials

variable {K : Type*} [NormedField K] [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K]

theorem klarge_of_lead {q : K[X]} (hd : 0 < q.natDegree) (hl : 0 ≤ q.leadingCoeff) (B : K) :
    ∃ Y, ∀ y, Y ≤ y → B ≤ q.eval y :=
  Filter.eventually_atTop.1 ((q.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.1 hd)
    hl).eventually_ge_atTop B)

variable {δ : K} {p : K[X]}

theorem kmono_facts (hδ : 0 < δ) (hp : KMono δ fun x => p.eval x) : 0 < p.natDegree ∧ 0 < p.leadingCoeff := by
  have hd : 0 < p.natDegree := by
    by_contra h0
    obtain ⟨r, hr⟩ : ∃ r : K, p = C r := ⟨_, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)⟩
    have h2 := hp.2 0 δ le_rfl (by rw [zero_add])
    simp only [hr, eval_C] at h2
    linarith
  refine ⟨hd, ?_⟩
  by_contra h0
  obtain ⟨Y, hY⟩ := klarge_of_lead (q := -p) (by rwa [natDegree_neg]) (by rw [leadingCoeff_neg]; linarith) 1
  have h1 := hY (max Y 0) (le_max_left _ _)
  have h2 : 0 ≤ p.eval (max Y 0) := hp.1 (max Y 0) (le_max_right _ _)
  rw [eval_neg] at h1
  linarith

omit [OrderTopology K] in
theorem klinear_of_degree_one (hδ : 0 < δ) (hp : KMono δ fun x => p.eval x) (h1 : p.natDegree = 1) :
    1 ≤ p.leadingCoeff ∧ ∀ y, p.eval y = p.leadingCoeff * y + p.eval 0 := by
  obtain ⟨r, s, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one h1.le
  have hr : (C r * X + C s : K[X]).leadingCoeff = r := by
    rw [leadingCoeff, h1, coeff_add, coeff_C_mul, coeff_X_one, coeff_C_succ, mul_one, add_zero]
  have ev : ∀ y, (C r * X + C s : K[X]).eval y = r * y + s := fun y => by
    rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
  have h2 := hp.2 0 δ le_rfl (by rw [zero_add])
  simp only [ev] at h2
  refine ⟨?_, fun y => ?_⟩
  · rw [hr]
    have h4 : 1 * δ ≤ r * δ := by linarith
    exact le_of_mul_le_mul_right h4 hδ
  · rw [ev, ev, hr, mul_zero, zero_add]

/-- A polynomial of degree at least two with a positive leading coefficient has unbounded increments. -/
theorem big_of_degree (h1 : 2 ≤ p.natDegree) (hl : 0 < p.leadingCoeff) {t : K} (ht : 0 < t) (B : K) :
    ∃ Y, ∀ y, Y ≤ y → p.eval y + B ≤ p.eval (y + t) := by
  obtain ⟨n, hn⟩ : ∃ n, p.natDegree = n + 2 := ⟨p.natDegree - 2, by omega⟩
  have hq : ∀ y, (taylor t p - p).eval y = p.eval (y + t) - p.eval y := fun y => by
    rw [eval_sub, taylor_apply, eval_comp, eval_add, eval_X, eval_C]
  have hlead : p.coeff (n + 2) = p.leadingCoeff := by rw [leadingCoeff, hn]
  have e0 : (hasseDeriv (n + 1) p).coeff 0 = p.coeff (n + 1) := by
    rw [hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
  have e1 : (hasseDeriv (n + 1) p).coeff 1 = ((n : K) + 2) * p.leadingCoeff := by
    rw [hasseDeriv_coeff, show 1 + (n + 1) = (n + 1) + 1 from Nat.add_comm _ _, Nat.choose_succ_self_right,
      ← hlead]
    show ((n + 1 + 1 : ℕ) : K) * p.coeff (n + 2) = ((n : K) + 2) * p.coeff (n + 2)
    push_cast
    ring
  have d1 : (hasseDeriv (n + 1) p).natDegree < 2 :=
    lt_of_le_of_lt (natDegree_hasseDeriv_le p (n + 1)) (by omega)
  have d2 : (hasseDeriv (n + 2) p).natDegree < 1 :=
    lt_of_le_of_lt (natDegree_hasseDeriv_le p (n + 2)) (by omega)
  have hc : (taylor t p - p).coeff (n + 1) = ((n : K) + 2) * p.leadingCoeff * t := by
    rw [coeff_sub, taylor_coeff, eval_eq_sum_range' d1, Finset.sum_range_succ, Finset.sum_range_one, e0, e1]
    ring
  have hdeg : (taylor t p - p).natDegree ≤ n + 1 := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rcases Nat.lt_or_ge (n + 2) N with h | h
    · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor, hn]; exact h),
        coeff_eq_zero_of_natDegree_lt (by rw [hn]; exact h), sub_zero]
    · obtain rfl : N = n + 2 := by omega
      rw [coeff_sub, taylor_coeff, eval_eq_sum_range' d2, Finset.sum_range_one, hasseDeriv_coeff, zero_add,
        Nat.choose_self, Nat.cast_one, one_mul, pow_zero, mul_one, sub_self]
  have hpos : 0 < (taylor t p - p).coeff (n + 1) := by
    rw [hc]
    exact mul_pos (mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) two_pos) hl) ht
  have hd2 : (taylor t p - p).natDegree = n + 1 := le_antisymm hdeg (le_natDegree_of_ne_zero hpos.ne')
  obtain ⟨Y, hY⟩ := klarge_of_lead (q := taylor t p - p) (by omega)
    (by rw [leadingCoeff, hd2]; exact hpos.le) B
  refine ⟨Y, fun y hy => ?_⟩
  have h2 := hY y hy
  rw [hq] at h2
  linarith

/-- The polynomial of a word. -/
noncomputable def kpoly (p : ℕ → K[X]) : List ℕ → K[X]
  | [] => X
  | a :: w => (p a).comp (kpoly p w)

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
theorem kpoly_eval (p : ℕ → K[X]) (w : List ℕ) (x : K) :
    kval (fun a y => (p a).eval y) w x = (kpoly p w).eval x := by
  induction w with
  | nil => exact eval_X.symm
  | cons a w ih =>
    show (p a).eval (kval (fun a y => (p a).eval y) w x) = ((p a).comp (kpoly p w)).eval x
    rw [ih, eval_comp]

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
theorem kpoly_natDegree (p : ℕ → K[X]) (w : List ℕ) :
    (kpoly p w).natDegree = (w.map fun a => (p a).natDegree).prod := by
  induction w with
  | nil => exact natDegree_X
  | cons a w ih =>
    show ((p a).comp (kpoly p w)).natDegree = _
    rw [natDegree_comp, ih, List.map_cons, List.prod_cons]

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
theorem kpoly_lead {p : ℕ → K[X]} (hd : ∀ a, 0 < (p a).natDegree) {L : Finset ℕ} (w : List ℕ)
    (hL : ∀ x ∈ w, x ∈ L) : (kpoly p w).leadingCoeff =
      ∏ l ∈ L, (p l).leadingCoeff ^ pre (fun a => (p a).natDegree) l w := by
  induction w with
  | nil =>
    show (X : K[X]).leadingCoeff = ∏ l ∈ L, (p l).leadingCoeff ^ 0
    rw [leadingCoeff_X]
    exact (Finset.prod_eq_one fun l _ => pow_zero _).symm
  | cons a w ih =>
    have h0 : (kpoly p w).natDegree ≠ 0 := by
      rw [kpoly_natDegree]
      exact (prod_pos_map hd w).ne'
    show ((p a).comp (kpoly p w)).leadingCoeff = _
    rw [leadingCoeff_comp h0, ih fun x hx => hL x (List.mem_cons_of_mem _ hx)]
    have h1 : ∀ l ∈ L, (p l).leadingCoeff ^ pre (fun a => (p a).natDegree) l (a :: w) =
        ((p l).leadingCoeff ^ pre (fun a => (p a).natDegree) l w) ^ (p a).natDegree *
          if a = l then (p l).leadingCoeff else 1 := fun l _ => by
      rw [pre_cons, pow_add, mul_comm (p a).natDegree, pow_mul]
      split_ifs
      · rw [pow_one]
      · rw [pow_zero]
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_ite_eq,
      if_pos (hL a List.mem_cons_self), mul_comm]

theorem kexists_lt_of_degree {P Q : K[X]} (hQ : 0 < Q.leadingCoeff) (h : P.natDegree < Q.natDegree) :
    ∃ x, 0 ≤ x ∧ P.eval x < Q.eval x := by
  obtain ⟨Y, hY⟩ := klarge_of_lead (q := Q - P)
    (by rw [natDegree_sub_eq_left_of_natDegree_lt h]; omega)
    (by rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree h)]; exact hQ.le) 1
  have h2 := hY (max Y 0) (le_max_left _ _)
  rw [eval_sub] at h2
  exact ⟨max Y 0, le_max_right _ _, by linarith⟩

theorem kexists_lt_of_lead {P Q : K[X]} (hd : P.natDegree = Q.natDegree) (h0 : 0 < Q.natDegree)
    (h : P.leadingCoeff < Q.leadingCoeff) : ∃ x, 0 ≤ x ∧ P.eval x < Q.eval x := by
  have h1 : (Q - P).coeff Q.natDegree = Q.leadingCoeff - P.leadingCoeff := by
    rw [coeff_sub, leadingCoeff, leadingCoeff, hd]
  have h2 : (Q - P).natDegree = Q.natDegree := by
    refine le_antisymm ((natDegree_sub_le Q P).trans (max_le le_rfl hd.le)) (le_natDegree_of_ne_zero ?_)
    rw [h1]
    exact (sub_pos.2 h).ne'
  obtain ⟨Y, hY⟩ := klarge_of_lead (q := Q - P) (by rw [h2]; exact h0)
    (by rw [leadingCoeff, h2, h1]; linarith) 1
  have h3 := hY (max Y 0) (le_max_left _ _)
  rw [eval_sub] at h3
  exact ⟨max Y 0, le_max_right _ _, by linarith⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
theorem qPre_natCast (m : ℕ → ℕ) (a : ℕ) (w : List ℕ) :
    qPre (fun x => (m x : K)) a w = ((pre m a w : ℕ) : K) := by
  induction w with
  | nil => exact Nat.cast_zero.symm
  | cons x w ih =>
    show (m x : K) * qPre (fun x => (m x : K)) a w + (if x = a then 1 else 0) =
      ((m x * pre m a w + if x = a then 1 else 0 : ℕ) : K)
    rw [ih]
    split_ifs <;> push_cast <;> ring

variable [Archimedean K]

/-- If no linear functions over the field orient the rule `u -> v` and there is no tie, no strictly
monotone polynomials over the field orient it. -/
theorem not_kPolyOriented {u v : List ℕ} (h1 : ∀ a, u.count a ≤ v.count a)
    (h2 : ∀ m : ℕ → K, (∀ x, 1 ≤ m x) → (∀ x, u.count x < v.count x → m x = 1) →
      ∀ a, qPre m a u ≤ qPre m a v)
    (h3 : ∀ m : ℕ → ℕ, (∀ x, 1 ≤ m x) → (∀ x, u.count x < v.count x → m x = 1) →
      ∀ a, u.count a < v.count a → pre m a u ≠ pre m a v)
    {p : ℕ → K[X]} (hδ : 0 < δ) (hp : ∀ a, KMono δ fun x => (p a).eval x) :
    ∃ x, 0 ≤ x ∧ kval (fun a y => (p a).eval y) u x ≤ kval (fun a y => (p a).eval y) v x := by
  classical
  have h2N : ∀ m : ℕ → ℕ, (∀ x, 1 ≤ m x) → (∀ x, u.count x < v.count x → m x = 1) →
      ∀ a, pre m a u ≤ pre m a v := fun m hm hmA a => by
    have h := h2 (fun x => (m x : K)) (fun x => Nat.one_le_cast.2 (hm x))
      (fun x hx => by
        show ((m x : ℕ) : K) = 1
        rw [hmA x hx, Nat.cast_one]) a
    rw [qPre_natCast, qPre_natCast] at h
    exact_mod_cast h
  have hal := al_of_le h1 h2N
  have fac := fun a => kmono_facts hδ (hp a)
  have hd : ∀ a, 0 < (p a).natDegree := fun a => (fac a).1
  have back : (∃ x, 0 ≤ x ∧ (kpoly p u).eval x < (kpoly p v).eval x) →
      ∃ x, 0 ≤ x ∧ kval (fun a y => (p a).eval y) u x ≤ kval (fun a y => (p a).eval y) v x := by
    rintro ⟨x, hx, h⟩
    rw [← kpoly_eval, ← kpoly_eval] at h
    exact ⟨x, hx, h.le⟩
  have hLu : ∀ x ∈ u, x ∈ (u ++ v).toFinset := fun x hx => List.mem_toFinset.2 (List.mem_append_left _ hx)
  have hLv : ∀ x ∈ v, x ∈ (u ++ v).toFinset := fun x hx => List.mem_toFinset.2 (List.mem_append_right _ hx)
  have hdeg := prod_diff (fun a => (p a).natDegree) h1
  have hpu : 0 < (u.map fun a => (p a).natDegree).prod := prod_pos_map hd u
  by_cases hA : ∀ a, u.count a < v.count a → (p a).natDegree = 1
  · have h4 : ((v.diff u).map fun a => (p a).natDegree).prod = 1 := by
      refine List.prod_eq_one fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have h5 := List.count_pos_iff.2 hz
      rw [List.count_diff] at h5
      exact hA z (by omega)
    rw [h4, mul_one] at hdeg
    have hlin := fun a ha => klinear_of_degree_one hδ (hp a) (hA a ha)
    by_cases hc : ∃ a, u.count a < v.count a ∧ (1 : K) < (p a).leadingCoeff
    · obtain ⟨a, ha, hca⟩ := hc
      refine back (kexists_lt_of_lead (by rw [kpoly_natDegree, kpoly_natDegree, hdeg])
        (by rw [kpoly_natDegree, hdeg]; exact hpu) ?_)
      rw [kpoly_lead hd u hLu, kpoly_lead hd v hLv]
      refine Finset.prod_lt_prod (fun l _ => pow_pos (fac l).2 _) (fun l _ => ?_)
        ⟨a, hLv a (List.count_pos_iff.1 (by omega)),
          pow_lt_pow_right₀ hca (lt_of_le_of_ne (h2N _ hd hA a) (h3 _ hd hA a ha))⟩
      by_cases hl : u.count l < v.count l
      · exact pow_le_pow_right₀ (hlin l hl).1 (h2N _ hd hA l)
      · rw [hal.pre_eq (m := fun a => (p a).natDegree) hA hl]
    · push_neg at hc
      have h5 : ∀ a, u.count a < v.count a → ∀ y, (p a).eval y = y + (p a).eval 0 := fun a ha y => by
        obtain ⟨h6, h7⟩ := hlin a ha
        rw [h7 y, le_antisymm (hc a ha) h6, one_mul]
      let k : K → ℕ → K := fun M z => if u.count z < v.count z then 1 else
        if (p z).natDegree = 1 then (p z).leadingCoeff else M
      let g : ℕ → K := fun a => if u.count a < v.count a then (p a).eval 0 else 0
      have hk1 : ∀ M a, u.count a < v.count a → k M a = 1 := fun M a ha => if_pos ha
      have hk : ∀ M, 1 ≤ M → ∀ z, 1 ≤ k M z := fun M hM z => by
        show 1 ≤ if u.count z < v.count z then (1 : K) else
          if (p z).natDegree = 1 then (p z).leadingCoeff else M
        split_ifs with h6 h7
        · exact le_rfl
        · exact (klinear_of_degree_one hδ (hp z) h7).1
        · exact hM
      have hg : ∀ a, 0 ≤ g a := fun a => by
        show (0 : K) ≤ if u.count a < v.count a then (p a).eval 0 else 0
        split_ifs
        · exact (hp a).1 0 le_rfl
        · exact le_rfl
      have hle : ∀ M, 1 ≤ M → qVal (k M) g u 0 ≤ qVal (k M) g v 0 := fun M hM => by
        rw [qVal_zero _ _ u hLu, qVal_zero _ _ v hLv]
        exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (h2 _ (hk M hM) (hk1 M) l) (hg l)
      have hkz : ∀ z, ¬ u.count z < v.count z →
          (∃ c b, 1 ≤ c ∧ (∀ y, (p z).eval y = c * y + b) ∧ ∀ M, k M z = c) ∨
          ((∀ t, 0 < t → ∀ B, ∃ Y, ∀ y, Y ≤ y → (p z).eval y + B ≤ (p z).eval (y + t)) ∧
            ∀ M, k M z = M) := fun z hz => by
        by_cases h6 : (p z).natDegree = 1
        · obtain ⟨h7, h8⟩ := klinear_of_degree_one hδ (hp z) h6
          refine Or.inl ⟨_, _, h7, h8, fun M => ?_⟩
          show (if u.count z < v.count z then (1 : K) else
            if (p z).natDegree = 1 then (p z).leadingCoeff else M) = _
          rw [if_neg hz, if_pos h6]
        · refine Or.inr ⟨fun t ht B => big_of_degree (by have := hd z; omega) (fac z).2 ht B, fun M => ?_⟩
          show (if u.count z < v.count z then (1 : K) else
            if (p z).natDegree = 1 then (p z).leadingCoeff else M) = _
          rw [if_neg hz, if_neg h6]
      rcases kshift_states (f := fun a y => (p a).eval y) (e := fun a => (p a).eval 0) (g := g) (k := k) hδ hp h5
        hk1 hkz (fun a ha => if_pos ha) (fun z hz => if_neg hz) hal with ⟨t, h6, h7⟩ | ⟨h6, _⟩ | ⟨_, h7⟩
      · have h8 := hle 1 le_rfl
        rw [h7 1] at h8
        refine ⟨0, le_rfl, ?_⟩
        rw [h6 0 le_rfl]
        linarith
      · obtain ⟨Y, hY⟩ := h6 0
        refine ⟨max Y 0, le_max_right _ _, ?_⟩
        have h8 := hY (max Y 0) (le_max_left _ _)
        rwa [add_zero] at h8
      · obtain ⟨Y, hY⟩ := h7 1
        have h8 : qVal (k (max Y 1)) g v 0 + 1 ≤ qVal (k (max Y 1)) g u 0 := hY (max Y 1) (le_max_left _ _)
        have h9 := hle (max Y 1) (le_max_right _ _)
        linarith
  · push_neg at hA
    obtain ⟨a, ha, hda⟩ := hA
    refine back (kexists_lt_of_degree ?_ ?_)
    · rw [kpoly_lead hd v hLv]
      exact Finset.prod_pos fun l _ => pow_pos (fac l).2 _
    · rw [kpoly_natDegree, kpoly_natDegree, hdeg]
      have h4 : a ∈ v.diff u := List.count_pos_iff.1 (by rw [List.count_diff]; omega)
      have h5 : (p a).natDegree ∣ ((v.diff u).map fun a => (p a).natDegree).prod :=
        List.dvd_prod (List.mem_map_of_mem h4)
      have h6 := Nat.le_of_dvd (prod_pos_map hd _) h5
      have h7 := hd a
      exact lt_mul_of_one_lt_right hpu (by omega)

end KPolynomials

/-! ## Polynomials over the field from a tie -/

section KTie

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Polynomials over the field that keep nonnegative numbers and are strictly monotone for `x + δ ≤ y` lower
the value of `u` to the value of `v` by at least `δ`, for some positive number `δ`. -/
def KPolyOriented (K : Type*) [Field K] [LinearOrder K] (u v : List ℕ) : Prop :=
  ∃ δ : K, 0 < δ ∧ ∃ p : ℕ → K[X], (∀ a, KMono δ fun x => (p a).eval x) ∧
    ∀ x, 0 ≤ x → kval (fun a y => (p a).eval y) v x + δ ≤ kval (fun a y => (p a).eval y) u x

theorem kpow_add_le {Z σ : K} {D : ℕ} (hZ : 0 ≤ Z) (hσ : 1 ≤ σ) (hD : 1 ≤ D) : Z ^ D + σ ≤ (Z + σ) ^ D := by
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  have h0 : 0 ≤ σ := zero_le_one.trans hσ
  have h1 : Z ^ n ≤ (Z + σ) ^ n := pow_le_pow_left₀ hZ (le_add_of_nonneg_right h0) n
  have h2 : 1 ≤ (Z + σ) ^ n := one_le_pow₀ (hσ.trans (le_add_of_nonneg_left hZ))
  calc Z ^ (n + 1) + σ = Z ^ n * Z + 1 * σ := by rw [pow_succ, one_mul]
    _ ≤ (Z + σ) ^ n * Z + (Z + σ) ^ n * σ :=
      add_le_add (mul_le_mul_of_nonneg_right h1 hZ) (mul_le_mul_of_nonneg_right h2 h0)
    _ = (Z + σ) ^ (n + 1) := by rw [← mul_add, pow_succ]

variable {A : ℕ → Prop} [DecidablePred A]

/-- The functions for a tie at the letter `a`: a multiple for `a`, the identity for the other letters of `A`
and a power of a shift for each remaining letter. -/
def tieK (A : ℕ → Prop) [DecidablePred A] (a : ℕ) (c s : K) (m : ℕ → ℕ) (x : ℕ) (y : K) : K :=
  if x = a then c * y else if A x then y else (y + s) ^ m x

theorem tieK_mono {a : ℕ} {c s : K} {m : ℕ → ℕ} (hc : 1 ≤ c) (hs : 1 ≤ s) (hm : ∀ x, 1 ≤ m x) (x : ℕ) :
    KMono (1 : K) (tieK A a c s m x) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  constructor
  · intro y hy
    show 0 ≤ if x = a then c * y else if A x then y else (y + s) ^ m x
    split_ifs
    · exact mul_nonneg hc0 hy
    · exact hy
    · exact pow_nonneg (add_nonneg hy hs0) _
  · intro y z hy hyz
    show (if x = a then c * y else if A x then y else (y + s) ^ m x) + 1 ≤
      if x = a then c * z else if A x then z else (z + s) ^ m x
    split_ifs
    · have h1 := mul_le_mul_of_nonneg_left hyz hc0
      rw [mul_add, mul_one] at h1
      linarith
    · exact hyz
    · refine (kpow_add_le (add_nonneg hy hs0) le_rfl (hm x)).trans
        (pow_le_pow_left₀ (add_nonneg (add_nonneg hy hs0) zero_le_one) ?_ _)
      linarith

/-- The three states of the construction for two words with the same letters outside `A`. -/
theorem ktie_states {a N : ℕ} {c : K} {m : ℕ → ℕ} (ha : A a) (hc : 1 ≤ c) (hm : ∀ x, 1 ≤ m x)
    (hmA : ∀ x, A x → m x = 1) {u v : List ℕ} (h : Al A u v) (hN : v.count a ≤ N) :
    (∃ (I : K → K) (p q : ℕ), (∀ x, 0 ≤ x → 0 ≤ I x) ∧ q ≤ v.count a ∧
      (∀ x, kval (tieK A a c (c ^ N) m) u x = c ^ p * I x) ∧
      (∀ x, kval (tieK A a c (c ^ N) m) v x = c ^ q * I x) ∧
      ∀ m' : ℕ → ℕ, (∀ x, A x → m' x = 1) → pre m' a u + q = pre m' a v + p) ∨
    (∃ (I : K → K) (σ : K) (q r D p' q' : ℕ), (∀ x, 0 ≤ x → 0 ≤ I x) ∧ 1 ≤ σ ∧ c ^ N = σ * c ^ q ∧ q ≤ q' ∧
      1 ≤ D ∧ r ≤ v.length ∧
      (∀ x, 0 ≤ x → c ^ p' * (I x + c * σ) ^ D ≤ kval (tieK A a c (c ^ N) m) u x) ∧
      (∀ x, 0 ≤ x → kval (tieK A a c (c ^ N) m) v x ≤ c ^ q' * (I x + r * σ) ^ D) ∧
      pre m a u + q' = pre m a v + p') ∨
    FarBelow (fun M => pre (flatNum A M) a v) fun M => pre (flatNum A M) a u := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hs : 1 ≤ c ^ N := one_le_pow₀ hc
  have hnn : ∀ (w : List ℕ) {x : K}, 0 ≤ x → 0 ≤ kval (tieK A a c (c ^ N) m) w x := fun w x hx =>
    kval_nonneg (fun b => tieK_mono hc hs hm b) w hx
  have fa : ∀ y, tieK A a c (c ^ N) m a y = c * y := fun y => if_pos rfl
  have fb : ∀ b, A b → ¬ b = a → ∀ y, tieK A a c (c ^ N) m b y = y := fun b hb hne y => by
    show (if b = a then _ else if A b then y else _) = y
    rw [if_neg hne, if_pos hb]
  have fz : ∀ z, ¬ A z → ∀ y, tieK A a c (c ^ N) m z y = (y + c ^ N) ^ m z := fun z hz y => by
    have hne : ¬ z = a := by
      rintro rfl
      exact hz ha
    show (if z = a then _ else if A z then y else _) = _
    rw [if_neg hne, if_neg hz]
  have pa : ∀ (m' : ℕ → ℕ), (∀ x, A x → m' x = 1) → ∀ w : List ℕ, pre m' a (a :: w) = pre m' a w + 1 :=
    fun m' h' w => by rw [pre_cons, h' a ha, one_mul, if_pos rfl]
  have pb : ∀ (m' : ℕ → ℕ), (∀ x, A x → m' x = 1) → ∀ b, A b → ¬ b = a → ∀ w : List ℕ,
      pre m' a (b :: w) = pre m' a w := fun m' h' b hb hne w => by
    rw [pre_cons, h' b hb, one_mul, if_neg hne, add_zero]
  have pz : ∀ (m' : ℕ → ℕ) z, ¬ A z → ∀ w : List ℕ, pre m' a (z :: w) = m' z * pre m' a w :=
    fun m' z hz w => by
    have hne : ¬ z = a := by
      rintro rfl
      exact hz ha
    rw [pre_cons, if_neg hne, add_zero]
  have hflat : ∀ M x, A x → flatNum A M x = 1 := fun M x hx => if_pos hx
  induction h with
  | nil => exact Or.inl ⟨fun x => x, 0, 0, fun x hx => hx, Nat.zero_le _, fun x => by rw [pow_zero, one_mul]; rfl,
      fun x => by rw [pow_zero, one_mul]; rfl, fun _ _ => rfl⟩
  | @left b u v hb _ ih =>
    by_cases hba : b = a
    · subst hba
      rcases ih hN with ⟨I, p, q, h0, h1, h2, h3, h4⟩ |
        ⟨I, σ, q, r, D, p', q', h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ | h1
      · refine Or.inl ⟨I, p + 1, q, h0, h1, fun x => ?_, h3, fun m' h' => ?_⟩
        · show tieK A b c (c ^ N) m b _ = _
          rw [fa, h2, pow_succ, mul_comm (c ^ p) c, mul_assoc]
        · have := h4 m' h'
          rw [pa m' h']
          omega
      · refine Or.inr (Or.inl ⟨I, σ, q, r, D, p' + 1, q', h0, h1, h2, h3, h4, h5, fun x hx => ?_, h7, ?_⟩)
        · show _ ≤ tieK A b c (c ^ N) m b _
          rw [fa, pow_succ, mul_comm (c ^ p') c, mul_assoc]
          exact mul_le_mul_of_nonneg_left (h6 x hx) hc0
        · rw [pa m hmA]
          omega
      · refine Or.inr (Or.inr ?_)
        have := h1.add_right 1
        rwa [show (fun M => pre (flatNum A M) b (b :: u)) = fun M => pre (flatNum A M) b u + 1 from
          funext fun M => pa _ (hflat M) u]
    · have e1 : ∀ x, kval (tieK A a c (c ^ N) m) (b :: u) x = kval (tieK A a c (c ^ N) m) u x :=
        fun x => fb b hb hba _
      rcases ih hN with ⟨I, p, q, h0, h1, h2, h3, h4⟩ |
        ⟨I, σ, q, r, D, p', q', h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ | h1
      · exact Or.inl ⟨I, p, q, h0, h1, fun x => (e1 x).trans (h2 x), h3, fun m' h' => by
          rw [pb m' h' b hb hba]
          exact h4 m' h'⟩
      · exact Or.inr (Or.inl ⟨I, σ, q, r, D, p', q', h0, h1, h2, h3, h4, h5,
          fun x hx => (h6 x hx).trans (e1 x).ge, h7, by
          rw [pb m hmA b hb hba]
          exact h8⟩)
      · refine Or.inr (Or.inr ?_)
        rwa [show (fun M => pre (flatNum A M) a (b :: u)) = fun M => pre (flatNum A M) a u from
          funext fun M => pb _ (hflat M) b hb hba u]
  | @right b u v hb _ ih =>
    by_cases hba : b = a
    · subst hba
      have hcount : (b :: v).count b = v.count b + 1 := List.count_cons_self
      rcases ih (by omega) with ⟨I, p, q, h0, h1, h2, h3, h4⟩ |
        ⟨I, σ, q, r, D, p', q', h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ | h1
      · refine Or.inl ⟨I, p, q + 1, h0, by omega, h2, fun x => ?_, fun m' h' => ?_⟩
        · show tieK A b c (c ^ N) m b _ = _
          rw [fa, h3, pow_succ, mul_comm (c ^ q) c, mul_assoc]
        · have := h4 m' h'
          rw [pa m' h']
          omega
      · refine Or.inr (Or.inl ⟨I, σ, q, r, D, p', q' + 1, h0, h1, h2, by omega, h4, ?_, h6, fun x hx => ?_, ?_⟩)
        · rw [List.length_cons]
          omega
        · show tieK A b c (c ^ N) m b _ ≤ _
          rw [fa, pow_succ, mul_comm (c ^ q') c, mul_assoc]
          exact mul_le_mul_of_nonneg_left (h7 x hx) hc0
        · rw [pa m hmA]
          omega
      · refine Or.inr (Or.inr ?_)
        have := h1.add_left 1
        rwa [show (fun M => pre (flatNum A M) b (b :: v)) = fun M => pre (flatNum A M) b v + 1 from
          funext fun M => pa _ (hflat M) v]
    · have e1 : ∀ x, kval (tieK A a c (c ^ N) m) (b :: v) x = kval (tieK A a c (c ^ N) m) v x :=
        fun x => fb b hb hba _
      have hcount : (b :: v).count a = v.count a := List.count_cons_of_ne hba
      rcases ih (by omega) with ⟨I, p, q, h0, h1, h2, h3, h4⟩ |
        ⟨I, σ, q, r, D, p', q', h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ | h1
      · exact Or.inl ⟨I, p, q, h0, by omega, h2, fun x => (e1 x).trans (h3 x), fun m' h' => by
          rw [pb m' h' b hb hba]
          exact h4 m' h'⟩
      · exact Or.inr (Or.inl ⟨I, σ, q, r, D, p', q', h0, h1, h2, h3, h4, by rw [List.length_cons]; omega, h6,
          fun x hx => (e1 x).le.trans (h7 x hx), by
          rw [pb m hmA b hb hba]
          exact h8⟩)
      · refine Or.inr (Or.inr ?_)
        rwa [show (fun M => pre (flatNum A M) a (b :: v)) = fun M => pre (flatNum A M) a v from
          funext fun M => pb _ (hflat M) b hb hba v]
  | @both z u v hz _ ih =>
    have hza : ¬ z = a := by
      rintro rfl
      exact hz ha
    have hcount : (z :: v).count a = v.count a := List.count_cons_of_ne hza
    have e1 : ∀ (w : List ℕ) x, kval (tieK A a c (c ^ N) m) (z :: w) x =
        (kval (tieK A a c (c ^ N) m) w x + c ^ N) ^ m z := fun w x => fz z hz _
    have hflatz : ∀ w : List ℕ, (fun M => pre (flatNum A M) a (z :: w)) = fun M => M * pre (flatNum A M) a w :=
      fun w => funext fun M => by
        rw [pz _ z hz, show flatNum A M z = M from if_neg hz]
    rcases ih (by omega) with ⟨I, p, q, h0, h1, h2, h3, h4⟩ |
      ⟨I, σ, q, r, D, p', q', h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ | h1
    · rcases lt_trichotomy p q with hpq | rfl | hpq
      · -- the word `u` has fewer places of `a` in the innermost region with a difference
        have hqN : q ≤ N := h1.trans (by omega)
        refine Or.inr (Or.inl ⟨I, c ^ (N - q), q, 1, m z, p * m z, q * m z, h0, one_le_pow₀ hc, ?_, ?_, hm z, ?_,
          fun x hx => ?_, fun x hx => ?_, ?_⟩)
        · rw [← pow_add, Nat.sub_add_cancel hqN]
        · exact Nat.le_mul_of_pos_right _ (hm z)
        · rw [List.length_cons]
          omega
        · rw [e1, h2, pow_mul, ← mul_pow]
          refine pow_le_pow_left₀ (mul_nonneg (pow_nonneg hc0 _)
            (add_nonneg (h0 x hx) (mul_nonneg hc0 (pow_nonneg hc0 _)))) ?_ _
          rw [mul_add, ← pow_succ', ← pow_add]
          exact add_le_add le_rfl (pow_le_pow_right₀ hc (by omega))
        · rw [e1, h3, pow_mul, ← mul_pow, Nat.cast_one, one_mul, mul_add, ← pow_add, Nat.add_sub_cancel' hqN]
        · have := congrArg (fun n => m z * n) (h4 m hmA)
          simp only [mul_add] at this
          rw [pz m z hz, pz m z hz, mul_comm q, mul_comm p]
          exact this
      · refine Or.inl ⟨fun x => kval (tieK A a c (c ^ N) m) (z :: u) x, 0, 0, fun x hx => hnn _ hx, Nat.zero_le _,
          fun x => by rw [pow_zero, one_mul], fun x => ?_, fun m' h' => ?_⟩
        · show kval (tieK A a c (c ^ N) m) (z :: v) x = c ^ 0 * kval (tieK A a c (c ^ N) m) (z :: u) x
          rw [pow_zero, one_mul, e1, e1, h2, h3]
        · rw [pz m' z hz, pz m' z hz, Nat.add_right_cancel (h4 m' h')]
      · refine Or.inr (Or.inr ?_)
        rw [hflatz u, hflatz v]
        exact farBelow_mul_self fun M => by
          have := h4 (flatNum A M) (hflat M)
          omega
    · have hσ0 : 0 ≤ σ := zero_le_one.trans h1
      refine Or.inr (Or.inl ⟨I, σ, q, r + 1, D * m z, p' * m z, q' * m z, h0, h1, h2, ?_, ?_, ?_, fun x hx => ?_,
        fun x hx => ?_, ?_⟩)
      · exact h3.trans (Nat.le_mul_of_pos_right _ (hm z))
      · exact Nat.mul_pos h4 (hm z)
      · rw [List.length_cons]
        omega
      · rw [e1, pow_mul, pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hc0 _) (pow_nonneg (add_nonneg (h0 x hx)
          (mul_nonneg hc0 hσ0)) _)) ((h6 x hx).trans (le_add_of_nonneg_right (zero_le_one.trans hs))) _
      · rw [e1, pow_mul, pow_mul, ← mul_pow]
        refine pow_le_pow_left₀ (add_nonneg (hnn v hx) (zero_le_one.trans hs)) ?_ _
        have h9 : 0 ≤ I x + r * σ := add_nonneg (h0 x hx) (mul_nonneg (Nat.cast_nonneg _) hσ0)
        calc kval (tieK A a c (c ^ N) m) v x + c ^ N
            ≤ c ^ q' * (I x + r * σ) ^ D + c ^ q' * σ := by
              refine add_le_add (h7 x hx) ?_
              rw [h2, mul_comm]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc h3) hσ0
          _ = c ^ q' * ((I x + r * σ) ^ D + σ) := (mul_add _ _ _).symm
          _ ≤ c ^ q' * (I x + r * σ + σ) ^ D :=
              mul_le_mul_of_nonneg_left (kpow_add_le h9 h1 h4) (pow_nonneg hc0 _)
          _ = c ^ q' * (I x + ((r + 1 : ℕ) : K) * σ) ^ D := by
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
      · have := congrArg (fun n => m z * n) h8
        simp only [mul_add] at this
        rw [pz m z hz, pz m z hz, mul_comm q', mul_comm p']
        exact this
    · refine Or.inr (Or.inr ?_)
      rw [hflatz u, hflatz v]
      exact h1.mul fun M hM => hM

/-- Polynomials over the field with natural coefficients lower the value of the left side of every
rule with a tie that no linear functions over the natural numbers orient. -/
theorem kPoly_of_tie {u v : List ℕ} (h1 : ∀ a, u.count a ≤ v.count a)
    (h2 : ∀ m : ℕ → ℕ, (∀ x, 1 ≤ m x) → (∀ x, u.count x < v.count x → m x = 1) →
      ∀ a, pre m a u ≤ pre m a v)
    {m : ℕ → ℕ} (hm : ∀ x, 1 ≤ m x) (hmA : ∀ x, u.count x < v.count x → m x = 1) {a : ℕ}
    (ha : u.count a < v.count a) (h : pre m a u = pre m a v) : KPolyOriented K u v := by
  let c : K := (v.length : K) + 1
  have hc : 1 ≤ c := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  let A : ℕ → Prop := fun x => u.count x < v.count x
  let p : ℕ → K[X] := fun x => if x = a then C c * X else if A x then X else (X + C (c ^ v.count a)) ^ m x
  have hp : (fun x y => (p x).eval y) = tieK A a c (c ^ v.count a) m := by
    funext x y
    show (if x = a then C c * X else if A x then X else (X + C (c ^ v.count a)) ^ m x : K[X]).eval y =
      if x = a then c * y else if A x then y else (y + c ^ v.count a) ^ m x
    split_ifs
    · rw [eval_mul, eval_C, eval_X]
    · exact eval_X
    · rw [eval_pow, eval_add, eval_X, eval_C]
  refine ⟨1, one_pos, p, fun x => ?_, fun x hx => ?_⟩
  · rw [show (fun y => (p x).eval y) = tieK A a c (c ^ v.count a) m x from congrFun hp x]
    exact tieK_mono hc (one_le_pow₀ hc) hm x
  · rw [hp]
    rcases ktie_states (A := A) (N := v.count a) ha hc hm hmA (al_of_le h1 h2) le_rfl with
      ⟨I, q, r, _, _, _, _, h6⟩ | ⟨I, σ, q, r, D, p', q', h0, h3, _, _, h4, h5, h6, h7, h8⟩ | h3
    · have h7 := h6 m hmA
      have h8 := h6 (fun _ => 1) fun _ _ => rfl
      rw [pre_one, pre_one] at h8
      omega
    · have h9 : q' = p' := by omega
      subst h9
      have hσ0 : 0 ≤ σ := zero_le_one.trans h3
      have h10 : 0 ≤ I x + r * σ := add_nonneg (h0 x hx) (mul_nonneg (Nat.cast_nonneg _) hσ0)
      have h11 : I x + r * σ + 1 ≤ I x + c * σ := by
        have h12 : ((r : K) + 1) * σ ≤ c * σ :=
          mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.2 h5) le_rfl) hσ0
        rw [add_mul, one_mul] at h12
        linarith
      have h13 : (I x + r * σ) ^ D + 1 ≤ (I x + c * σ) ^ D :=
        (kpow_add_le h10 le_rfl h4).trans (pow_le_pow_left₀ (add_nonneg h10 zero_le_one) h11 D)
      have h14 : 1 ≤ c ^ q' := one_le_pow₀ hc
      have h15 := mul_le_mul_of_nonneg_left h13 (zero_le_one.trans h14)
      rw [mul_add, mul_one] at h15
      have h16 := h6 x hx
      have h17 := h7 x hx
      linarith
    · obtain ⟨M, hM⟩ := h3 1
      have h4 := hM (max M 1) (le_max_left _ _)
      have h5 := h2 (flatNum A (max M 1)) (fun x => by
        show 1 ≤ if A x then 1 else max M 1
        split_ifs
        · exact le_rfl
        · exact le_max_right _ _) (fun x hx => if_pos hx) a
      exact absurd (h4.trans h5) (Nat.not_succ_le_self _)

/-- Linear functions over the field are polynomials over the field. -/
theorem kPoly_of_field {u v : List ℕ} (h : FieldOriented K u v) : KPolyOriented K u v := by
  obtain ⟨m, c, hmc, δ, hδ, h⟩ := h
  have ev : ∀ a (y : K), (C (m a) * X + C (c a) : K[X]).eval y = m a * y + c a := fun a y => by
    rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
  refine ⟨δ, hδ, fun a => C (m a) * X + C (c a), fun a => ⟨fun x hx => ?_, fun x y hx hxy => ?_⟩, fun x hx => ?_⟩
  · show 0 ≤ (C (m a) * X + C (c a) : K[X]).eval x
    rw [ev]
    exact add_nonneg (mul_nonneg (zero_le_one.trans (hmc a).1) hx) (hmc a).2
  · show (C (m a) * X + C (c a) : K[X]).eval x + δ ≤ (C (m a) * X + C (c a) : K[X]).eval y
    rw [ev, ev]
    have h1 := mul_le_mul_of_nonneg_left hxy (zero_le_one.trans (hmc a).1)
    have h2 := mul_le_mul_of_nonneg_right (hmc a).1 hδ.le
    rw [mul_add] at h1
    rw [one_mul] at h2
    linarith
  · have e : ∀ w : List ℕ, kval (fun a y => (C (m a) * X + C (c a) : K[X]).eval y) w x = qVal m c w x := by
      intro w
      induction w with
      | nil => rfl
      | cons a w ih =>
        show (C (m a) * X + C (c a) : K[X]).eval (kval _ w x) = m a * qVal m c w x + c a
        rw [ev, ih]
    rw [e, e]
    exact h x hx

/-- Linear functions over the natural numbers are linear functions over the field. -/
theorem field_of_linear {u v : List ℕ} (h : LinOriented [(u, v)]) : FieldOriented K u v := by
  have cast : ∀ (m : ℕ → ℕ) (a : ℕ) (w : List ℕ), qPre (fun x => (m x : K)) a w = ((pre m a w : ℕ) : K) := by
    intro m a w
    induction w with
    | nil => exact Nat.cast_zero.symm
    | cons x w ih =>
      show (m x : K) * qPre (fun x => (m x : K)) a w + (if x = a then 1 else 0) =
        ((m x * pre m a w + if x = a then 1 else 0 : ℕ) : K)
      rw [ih]
      split_ifs <;> push_cast <;> ring
  rcases (oneRule_iff (u, v)).1 h with ⟨a, _, ha⟩ | ⟨m, hm, hmA, a, _, ha⟩
  · exact (fieldOriented_iff u v).2 (Or.inl ⟨a, ha⟩)
  · refine (fieldOriented_iff u v).2 (Or.inr ⟨fun x => (m x : K), fun x => Nat.one_le_cast.2 (hm x),
      fun x hx => ?_, a, ?_⟩)
    · show ((m x : ℕ) : K) = 1
      rw [hmA x hx, Nat.cast_one]
    rw [cast, cast]
    exact_mod_cast ha

end KTie

/-! ## The characterization and the comparison of the number domains -/

section Comparison

/-- First part. Strictly monotone polynomials over the field orient one string rule if and only if
linear functions over the field orient it or the rule has a tie. -/
theorem kPoly_iff {K : Type*} [NormedField K] [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K]
    [Archimedean K] (u v : List ℕ) : KPolyOriented K u v ↔ FieldOriented K u v ∨ Tie (u, v) := by
  constructor
  · rintro ⟨δ, hδ, p, hp, h⟩
    by_contra h0
    obtain ⟨h3, h4⟩ := not_or.1 h0
    rw [fieldOriented_iff, not_or] at h3
    obtain ⟨h5, h6⟩ := h3
    obtain ⟨x, hx, h7⟩ := not_kPolyOriented (K := K) (fun a => not_lt.1 fun h => h5 ⟨a, h⟩)
      (fun m hm hmA a => not_lt.1 fun h => h6 ⟨m, hm, hmA, a, h⟩)
      (fun m hm hmA a ha h => h4 ⟨m, hm, hmA, a, ha, h⟩) hδ hp
    have h8 := h x hx
    linarith
  · rintro (h | ⟨m, hm, hmA, a, ha, h⟩)
    · exact kPoly_of_field h
    · by_cases hl : LinOriented [(u, v)]
      · exact kPoly_of_field (field_of_linear hl)
      · obtain ⟨h1, h2⟩ := le_of_not_linear hl
        exact kPoly_of_tie h1 h2 hm hmA ha h

/-- Second part. Polynomials over the field orient every string rule that polynomials over the
natural numbers orient. -/
theorem kPoly_of_poly {K : Type*} [NormedField K] [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K]
    [Archimedean K] {u v : List ℕ} (h : PolyOriented [(u, v)]) : KPolyOriented K u v := by
  rcases (onePoly_iff (u, v) polyOriented_of_nat id).1 h with h | h
  · exact kPoly_of_field (field_of_linear h)
  · exact (kPoly_iff u v).2 (Or.inr h)

/-- Third part. Polynomials over the rational numbers and polynomials over the real numbers orient
the same string rules. -/
theorem kPoly_rat_iff_real (u v : List ℕ) : KPolyOriented ℚ u v ↔ KPolyOriented ℝ u v := by
  rw [kPoly_iff, kPoly_iff, fieldOriented_rat_iff_real]

/-- Last part. Polynomials over the rational numbers orient a string rule that no polynomials over
the natural numbers orient. -/
theorem kPoly_not_poly : KPolyOriented ℚ [1, 1, 1, 1, 0, 0, 1] [0, 0, 1, 1, 1, 1, 1, 0] ∧
    ¬ PolyOriented [([1, 1, 1, 1, 0, 0, 1], [0, 0, 1, 1, 1, 1, 1, 0])] :=
  ⟨kPoly_of_field fractions_not_polynomial.1, fractions_not_polynomial.2⟩

end Comparison

end ObservationBoundary.Meta.MatrixTermination
