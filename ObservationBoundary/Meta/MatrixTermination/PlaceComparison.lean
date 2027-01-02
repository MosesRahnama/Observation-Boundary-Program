/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.NumberAlgebras

set_option autoImplicit false

/-!
# Heights, degrees and slopes at one place of a list

Two lists under one binary symbol have the same length. All arguments except one have fixed values, so each
list gives a function of one argument. The two functions have the same height if addition, multiplication and
exponentiation define the binary function. They have the same degree if it is a polynomial and the same slope if
it is affine. So a comparison of the lists compares the heights, the degrees and the slopes of the arguments.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Polynomial Filter

/-! ## Degrees of functions -/

section Degrees

variable {f g : ℕ → ℕ} {m n : ℕ}

/-- For large arguments the function is between a power and a multiple of this power. -/
def Dge (m : ℕ) (f : ℕ → ℕ) : Prop := ∃ C, ∀ᶠ t in atTop, t ^ m ≤ f t ∧ f t ≤ C * t ^ m

theorem Dge.large (h : Dge m f) (hm : 1 ≤ m) : Tendsto f atTop atTop := by
  obtain ⟨C, hC⟩ := h
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [hC] with t ht
  exact (Nat.le_self_pow (by omega) t).trans ht.1

theorem Dge.comp (hf : Dge m f) (hg : Dge n g) (hn : 1 ≤ n) : Dge (n * m) fun t => f (g t) := by
  have h1 := hg.large hn
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C * D ^ m, ?_⟩
  filter_upwards [h1.eventually hC, hD] with t h2 h3
  constructor
  · rw [pow_mul]
    exact (Nat.pow_le_pow_left h3.1 m).trans h2.1
  · calc f (g t) ≤ C * g t ^ m := h2.2
      _ ≤ C * (D * t ^ n) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3.2 m)
      _ = C * D ^ m * t ^ (n * m) := by rw [mul_pow, pow_mul]; ring

theorem Dge.le (hf : Dge m f) (hg : Dge n g) (h : ∃ᶠ t in atTop, f t ≤ g t) : m ≤ n := by
  by_contra hmn
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  obtain ⟨t, h1, h2, h3, h4⟩ := (h.and_eventually (hC.and (hD.and (eventually_gt_atTop D)))).exists
  have h5 : t ^ (n + 1) ≤ D * t ^ n :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (h2.1.trans (h1.trans h3.2))
  have h6 : t ^ n * t ≤ t ^ n * D := by rw [← pow_succ, mul_comm _ D]; exact h5
  exact absurd (Nat.le_of_mul_le_mul_left h6 (Nat.pow_pos (by omega))) (not_le.2 h4)

theorem eval_le_mul_pow (q : ℕ[X]) {t : ℕ} (ht : 1 ≤ t) : q.eval t ≤ q.eval 1 * t ^ q.natDegree := by
  rw [eval_eq_sum_range, eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

/-- A polynomial with values at least the argument has a positive degree. -/
theorem Pol.dge (h : Pol f) (hf : ∀ᶠ t in atTop, t ≤ f t) : ∃ m, 1 ≤ m ∧ Dge m f := by
  obtain ⟨q, N, hN⟩ := h
  have hq : 0 < q.natDegree := by
    by_contra h0
    obtain ⟨t, h1, h2, h3⟩ := (hf.and ((eventually_ge_atTop N).and (eventually_gt_atTop (q.coeff 0)))).exists
    rw [hN t h2, eq_C_of_natDegree_eq_zero (by omega : q.natDegree = 0), eval_C] at h1
    omega
  refine ⟨q.natDegree, hq, q.eval 1, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 1)] with t ht
  rw [hN t (le_of_max_le_left ht)]
  refine ⟨?_, eval_le_mul_pow q (le_of_max_le_right ht)⟩
  rw [eval_lead]
  exact (Nat.le_mul_of_pos_left _ (lead_pos hq)).trans (Nat.le_add_left _ _)

/-- For large arguments the function is linear with a positive slope. -/
def Lin (m : ℕ) (f : ℕ → ℕ) : Prop := 1 ≤ m ∧ ∃ e, ∀ᶠ t in atTop, f t = m * t + e

theorem lin_id : Lin 1 fun t => t := ⟨le_rfl, 0, Eventually.of_forall fun t => by ring⟩

theorem Lin.ge (h : Lin m f) : ∀ᶠ t in atTop, t ≤ f t := by
  obtain ⟨h1, e, h2⟩ := h
  filter_upwards [h2] with t ht
  rw [ht]
  exact (Nat.le_mul_of_pos_left _ h1).trans (Nat.le_add_right _ _)

theorem Lin.large (h : Lin m f) : Tendsto f atTop atTop := tendsto_atTop_mono' atTop h.ge tendsto_id

theorem Lin.comp (hf : Lin m f) (hg : Lin n g) : Lin (m * n) fun t => f (g t) := by
  have h1 := hg.large
  obtain ⟨h2, e, h3⟩ := hf
  obtain ⟨h4, e', h5⟩ := hg
  refine ⟨Nat.mul_pos h2 h4, m * e' + e, ?_⟩
  filter_upwards [h1.eventually h3, h5] with t h6 h7
  rw [h6, h7]
  ring

/-- A polynomial with values at least the argument and a linear bound is linear for large arguments. -/
theorem Pol.linear (h : Pol f) (hf : ∀ᶠ t in atTop, t ≤ f t) (hb : ∃ C, ∀ᶠ t in atTop, f t ≤ C * t) :
    ∃ m, Lin m f := by
  obtain ⟨m, hm, h1⟩ := h.dge hf
  obtain ⟨C, hC⟩ := hb
  have h2 : Dge 1 fun t => (C + 1) * t := ⟨C + 1, Eventually.of_forall fun t => by
    rw [pow_one]
    exact ⟨Nat.le_mul_of_pos_left _ (Nat.succ_pos _), le_rfl⟩⟩
  have h3 : m ≤ 1 := h1.le h2 (hC.mono fun t ht => ht.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))).frequently
  obtain ⟨q, N, hN⟩ := h
  have h4 : q.natDegree ≤ 1 := by
    by_contra h4
    obtain ⟨t, h5, h6, h7⟩ := (hC.and ((eventually_ge_atTop N).and (eventually_gt_atTop C))).exists
    rw [hN t h6, eval_lead] at h5
    have h8 : t * t ≤ C * t := by
      calc t * t = t ^ 2 := (sq t).symm
        _ ≤ t ^ q.natDegree := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ q.leadingCoeff * t ^ q.natDegree := Nat.le_mul_of_pos_left _ (lead_pos (by omega))
        _ ≤ C * t := (Nat.le_add_left _ _).trans h5
    exact absurd (Nat.le_of_mul_le_mul_right h8 (by omega)) (not_le.2 h7)
  have h5 : ∀ᶠ t in atTop, f t = q.coeff 1 * t + q.coeff 0 := by
    filter_upwards [eventually_ge_atTop N] with t ht
    rw [hN t ht]
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h4]
    rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
  refine ⟨q.coeff 1, ?_, q.coeff 0, h5⟩
  by_contra h6
  obtain ⟨t, h7, h8, h9⟩ := (h5.and (hf.and (eventually_gt_atTop (q.coeff 0)))).exists
  rw [h7, show q.coeff 1 = 0 by omega] at h8
  omega

end Degrees

/-! ## Places of a list -/

section Places

variable {b : ℕ → ℕ → ℕ} {d : ℕ}

theorem height_left (hb : IsExp2 b) (hd : 2 ≤ d) (hge : ∀ x, d ≤ x → x ≤ b x d) :
    ∃ k, ∀ y, 2 ≤ y → Hgt k fun x => b x y := by
  rcases height2 hb with h | h
  · obtain ⟨c, N, hN⟩ := h d hd
    have h1 : b (N + d + c + 1) d = c := hN (N + d + c + 1) (by omega)
    have h2 := hge (N + d + c + 1) (by omega)
    omega
  · exact h

/-- Two functions of one place have the same height. -/
theorem Ctx.height (hb : IsExp2 b) (hd : 2 ≤ d) (h1 : ∀ x y, d ≤ x → d ≤ y → x ≤ b x y)
    (h2 : ∀ x y, d ≤ x → d ≤ y → y ≤ b x y) {C C' : ℕ → ℕ} (h : Ctx b d C C') : ∃ k, Hgt k C ∧ Hgt k C' := by
  obtain ⟨k₁, h3⟩ := height_left hb hd fun x hx => h1 x d hx le_rfl
  obtain ⟨k₂, h4⟩ := height_left hb.swap hd fun x hx => h2 d x le_rfl hx
  induction h with
  | here he he' => exact ⟨k₁, h3 _ (hd.trans he), h3 _ (hd.trans he')⟩
  | there he he' _ ih =>
    obtain ⟨k, h5, h6⟩ := ih
    exact ⟨k₂ + k, (h4 _ (hd.trans he)).comp h5, (h4 _ (hd.trans he')).comp h6⟩

theorem PlaceCmp.height (hb : IsExp2 b) (hd : 2 ≤ d) (h1 : ∀ x y, d ≤ x → d ≤ y → x ≤ b x y)
    (h2 : ∀ x y, d ≤ x → d ≤ y → y ≤ b x y) {f g : ℕ → ℕ} (h : PlaceCmp b d f g) {i j : ℕ} (hf : Hgt i f)
    (hg : Hgt j g) : j ≤ i := by
  obtain ⟨C, C', hC, h3⟩ := h
  obtain ⟨k, h4, h5⟩ := hC.height hb hd h1 h2
  have h6 := (h5.comp hg).le_of_frequently (h4.comp hf) ((eventually_ge_atTop d).mono h3).frequently
  omega

/-- The degree of a function of two arguments in the first one. -/
theorem degree_left {q : ℕ → ℕ → ℕ} (hq : IsPol2 q) (hbq : ∀ x y, 2 ≤ x → 2 ≤ y → b x y = q x y) (hd : 2 ≤ d)
    (hge : ∀ x, d ≤ x → x ≤ b x d) : ∃ m, 1 ≤ m ∧ ∀ y, 2 ≤ y → Dge m fun x => b x y := by
  rcases deg2 hq with h | ⟨m, h⟩
  · have h1 := hge d le_rfl
    rw [hbq d d hd hd, h d d hd hd] at h1
    omega
  · refine ⟨m, ?_, fun y hy => ?_⟩
    · by_contra h0
      obtain ⟨C, hC⟩ := h d hd
      have h1 := hge (d + C + 1) (by omega)
      have h2 : q (d + C + 1) d ≤ C * (d + C + 1) ^ m := (hC (d + C + 1) (by omega)).2
      rw [show m = 0 by omega, pow_zero, mul_one] at h2
      rw [hbq _ _ (by omega) hd] at h1
      omega
    · obtain ⟨C, hC⟩ := h y hy
      refine ⟨C, ?_⟩
      filter_upwards [eventually_ge_atTop 2] with t ht
      rw [hbq t y ht hy]
      exact hC t ht

/-- If the function of two arguments is a polynomial, two functions of one place have the same
positive degree. -/
theorem Ctx.degree {q : ℕ → ℕ → ℕ} (hq : IsPol2 q) (hbq : ∀ x y, 2 ≤ x → 2 ≤ y → b x y = q x y) (hd : 2 ≤ d)
    (h1 : ∀ x y, d ≤ x → d ≤ y → x ≤ b x y) (h2 : ∀ x y, d ≤ x → d ≤ y → y ≤ b x y) {C C' : ℕ → ℕ}
    (h : Ctx b d C C') : ∃ m, 1 ≤ m ∧ Dge m C ∧ Dge m C' := by
  obtain ⟨m₁, hm₁, h3⟩ := degree_left hq hbq hd fun x hx => h1 x d hx le_rfl
  obtain ⟨m₂, hm₂, h4⟩ := degree_left (b := fun x y => b y x) hq.swap (fun x y hx hy => hbq y x hy hx) hd
    fun x hx => h2 d x le_rfl hx
  induction h with
  | here he he' => exact ⟨m₁, hm₁, h3 _ (hd.trans he), h3 _ (hd.trans he')⟩
  | there he he' _ ih =>
    obtain ⟨m, hm, h5, h6⟩ := ih
    exact ⟨m * m₂, Nat.mul_pos hm hm₂, (h4 _ (hd.trans he)).comp h5 hm, (h4 _ (hd.trans he')).comp h6 hm⟩

theorem PlaceCmp.degree {q : ℕ → ℕ → ℕ} (hq : IsPol2 q) (hbq : ∀ x y, 2 ≤ x → 2 ≤ y → b x y = q x y) (hd : 2 ≤ d)
    (h1 : ∀ x y, d ≤ x → d ≤ y → x ≤ b x y) (h2 : ∀ x y, d ≤ x → d ≤ y → y ≤ b x y) {f g : ℕ → ℕ}
    (h : PlaceCmp b d f g) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hf : Dge i f) (hg : Dge j g) : j ≤ i := by
  obtain ⟨C, C', hC, h3⟩ := h
  obtain ⟨m, hm, h4, h5⟩ := hC.degree hq hbq hd h1 h2
  exact Nat.le_of_mul_le_mul_right
    ((h5.comp hg hj).le (h4.comp hf hi) ((eventually_ge_atTop d).mono h3).frequently) hm

/-- If the function of two arguments is affine, two functions of one place are affine with the same
positive slope. -/
theorem Ctx.affine {b₁ b₂ b₀ : ℕ} (hab : ∀ x y, 2 ≤ x → 2 ≤ y → b x y = b₁ * x + b₂ * y + b₀) (hb₁ : 1 ≤ b₁)
    (hb₂ : 1 ≤ b₂) (hd : 2 ≤ d) {C C' : ℕ → ℕ} (h : Ctx b d C C') :
    ∃ s, 1 ≤ s ∧ ∃ e e', ∀ x, d ≤ x → C x = s * x + e ∧ C' x = s * x + e' := by
  induction h with
  | @here e e' he he' =>
    refine ⟨b₁, hb₁, b₂ * e + b₀, b₂ * e' + b₀, fun x hx => ⟨?_, ?_⟩⟩
    · show b x e = _
      rw [hab x e (hd.trans hx) (hd.trans he), Nat.add_assoc]
    · show b x e' = _
      rw [hab x e' (hd.trans hx) (hd.trans he'), Nat.add_assoc]
  | @there C C' e e' he he' _ ih =>
    obtain ⟨s, hs, k, k', h1⟩ := ih
    refine ⟨b₂ * s, Nat.mul_pos hb₂ hs, b₁ * e + b₂ * k + b₀, b₁ * e' + b₂ * k' + b₀, fun x hx => ?_⟩
    obtain ⟨h2, h3⟩ := h1 x hx
    have h4 : x ≤ s * x := Nat.le_mul_of_pos_left _ hs
    constructor
    · show b e (C x) = _
      rw [hab e (C x) (hd.trans he) (by omega), h2]
      ring
    · show b e' (C' x) = _
      rw [hab e' (C' x) (hd.trans he') (by omega), h3]
      ring

theorem PlaceCmp.slope {b₁ b₂ b₀ : ℕ} (hab : ∀ x y, 2 ≤ x → 2 ≤ y → b x y = b₁ * x + b₂ * y + b₀) (hb₁ : 1 ≤ b₁)
    (hb₂ : 1 ≤ b₂) (hd : 2 ≤ d) {f g : ℕ → ℕ} (h : PlaceCmp b d f g) {m n : ℕ} (hf : Lin m f) (hg : Lin n g) :
    n ≤ m := by
  obtain ⟨C, C', hC, h3⟩ := h
  obtain ⟨s, hs, e, e', h4⟩ := hC.affine hab hb₁ hb₂ hd
  have hf' := hf.ge
  have hg' := hg.ge
  obtain ⟨hm, k, hk⟩ := hf
  obtain ⟨hn, k', hk'⟩ := hg
  by_contra hmn
  obtain ⟨t, h5, h6, h7, h8, h9, h10⟩ := (hf'.and (hg'.and (hk.and (hk'.and ((eventually_ge_atTop d).and
    (eventually_gt_atTop (s * k + e))))))).exists
  have h11 := h3 t h9
  rw [(h4 _ (h9.trans h6)).2, (h4 _ (h9.trans h5)).1, h7, h8] at h11
  have h12 : (m + 1) * t ≤ n * t := Nat.mul_le_mul_right _ (by omega)
  have h13 : s * ((m + 1) * t) ≤ s * (n * t + k') := Nat.mul_le_mul_left _ (h12.trans (Nat.le_add_right _ _))
  have h14 : s * ((m + 1) * t) = s * (m * t) + s * t := by ring
  have h15 : s * (m * t + k) = s * (m * t) + s * k := by ring
  have h16 : t ≤ s * t := Nat.le_mul_of_pos_left _ hs
  omega

end Places

end ObservationBoundary.Meta.MatrixTermination
