/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.OneRuleFieldPolynomial
import ObservationBoundary.Meta.MatrixTermination.StringLinearSystem

set_option autoImplicit false

/-!
# Finite string rewriting systems and polynomials over the rational and the real numbers

The degrees of polynomials are natural numbers for each field. The system of a list of equations gets one
more rule that forces a leading coefficient of more than one for the letter `o`. Strictly monotone polynomials
over the field orient this system if and only if the equations have a solution in positive natural numbers.
The degree of the polynomial of an unknown is its value. No algorithm decides, for the finite terminating
string rewriting systems, if polynomials over the rational or over the real numbers orient all rules.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

open Polynomial

namespace ObservationBoundary.Meta.MatrixTermination

/-! ## The system -/

section PolySystem

/-- Strictly monotone polynomials over the field that lower the value of the left side of each rule. -/
def SysKPoly (K : Type*) [Field K] [LinearOrder K] (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ δ : K, 0 < δ ∧ ∃ p : ℕ → K[X], (∀ a, KMono δ fun x => (p a).eval x) ∧
    ∀ ρ ∈ rs, ∀ x, 0 ≤ x → kval (fun a y => (p a).eval y) ρ.2 x + δ ≤ kval (fun a y => (p a).eval y) ρ.1 x

/-- The system of the equations with the rule `o n → n n o`. The letter `n` has the number `0`. -/
def polySys (E : Eqs) : List (List ℕ × List ℕ) := ([3, 0], [0, 0, 3]) :: linSys E

variable {E : Eqs}

/-! ## Degrees and leading coefficients of words -/

variable {K : Type*} [NormedField K] [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K]

/-- The leading coefficient of a word, from the degrees and the leading coefficients of its letters. -/
def leadW (l : ℕ → K) (d : ℕ → ℕ) : List ℕ → K
  | [] => 1
  | a :: w => l a * leadW l d w ^ d a

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
theorem leadW_append (l : ℕ → K) (d : ℕ → ℕ) (u v : List ℕ) :
    leadW l d (u ++ v) = leadW l d u * leadW l d v ^ (u.map d).prod := by
  induction u with
  | nil =>
    show leadW l d v = 1 * leadW l d v ^ (List.map d []).prod
    rw [List.map_nil, List.prod_nil, pow_one, one_mul]
  | cons a u ih =>
    show l a * leadW l d (u ++ v) ^ d a = l a * leadW l d u ^ d a * _
    rw [ih, mul_pow, ← pow_mul, List.map_cons, List.prod_cons, mul_comm (d a), mul_assoc]

omit [OrderTopology K] in
theorem leadW_pos {l : ℕ → K} (hl : ∀ a, 0 < l a) (d : ℕ → ℕ) (w : List ℕ) : 0 < leadW l d w := by
  induction w with
  | nil => exact one_pos
  | cons a w ih => exact mul_pos (hl a) (pow_pos ih _)

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
theorem kpoly_leadW {p : ℕ → K[X]} (hd : ∀ a, 0 < (p a).natDegree) (w : List ℕ) :
    (kpoly p w).leadingCoeff = leadW (fun a => (p a).leadingCoeff) (fun a => (p a).natDegree) w := by
  induction w with
  | nil => exact leadingCoeff_X
  | cons a w ih =>
    have h0 : (kpoly p w).natDegree ≠ 0 := by
      rw [kpoly_natDegree]
      exact (prod_pos_map hd w).ne'
    show ((p a).comp (kpoly p w)).leadingCoeff = _
    rw [leadingCoeff_comp h0, ih]
    rfl

/-- An oriented rule: the degree of the right side is at most the degree of the left side, and for equal
degrees the same holds for the leading coefficients. -/
theorem deg_lead_of_drop {p : ℕ → K[X]} {δ : K} (hδ : 0 < δ) (hp : ∀ a, KMono δ fun x => (p a).eval x)
    {u v : List ℕ} (h : ∀ x, 0 ≤ x → kval (fun a y => (p a).eval y) v x + δ ≤
      kval (fun a y => (p a).eval y) u x) :
    (v.map fun a => (p a).natDegree).prod ≤ (u.map fun a => (p a).natDegree).prod ∧
    ((v.map fun a => (p a).natDegree).prod = (u.map fun a => (p a).natDegree).prod →
      leadW (fun a => (p a).leadingCoeff) (fun a => (p a).natDegree) v ≤
        leadW (fun a => (p a).leadingCoeff) (fun a => (p a).natDegree) u) := by
  have hd : ∀ a, 0 < (p a).natDegree := fun a => (kmono_facts hδ (hp a)).1
  have hl : ∀ a, 0 < (p a).leadingCoeff := fun a => (kmono_facts hδ (hp a)).2
  have hv : 0 < (kpoly p v).leadingCoeff := by
    rw [kpoly_leadW hd]
    exact leadW_pos hl _ v
  constructor
  · by_contra h1
    rw [← kpoly_natDegree, ← kpoly_natDegree] at h1
    obtain ⟨x, hx, h2⟩ := kexists_lt_of_degree hv (not_le.1 h1)
    have h3 := h x hx
    rw [kpoly_eval, kpoly_eval] at h3
    linarith
  · intro he
    by_contra h1
    rw [← kpoly_leadW hd, ← kpoly_leadW hd] at h1
    rw [← kpoly_natDegree, ← kpoly_natDegree] at he
    obtain ⟨x, hx, h2⟩ := kexists_lt_of_lead he.symm (by
      rw [kpoly_natDegree]
      exact prod_pos_map hd v) (not_le.1 h1)
    have h3 := h x hx
    rw [kpoly_eval, kpoly_eval] at h3
    linarith

/-! ## From polynomials to a solution -/

omit [OrderTopology K] in
/-- The four inequalities of an equation `y = 1 + w` for the leading coefficients. -/
theorem succ_of_leads {g A B : K} {W Y : ℕ} (hg : 1 < g) (hA : 0 < A) (hB : 0 < B) (h1 : B ≤ g * A)
    (h2 : A ≤ g * B) (h3 : g ^ (3 * Y) * B ≤ g ^ (4 + 3 * W) * A) (h4 : g ^ (3 + 3 * W) * A ≤ g ^ (1 + 3 * Y) * B) :
    Y = 1 + W := by
  have hg0 : 0 < g := one_pos.trans hg
  have k1 : g ^ (3 * Y) ≤ g ^ (5 + 3 * W) := by
    refine le_of_mul_le_mul_right ?_ hB
    calc g ^ (3 * Y) * B ≤ g ^ (4 + 3 * W) * A := h3
      _ ≤ g ^ (4 + 3 * W) * (g * B) := mul_le_mul_of_nonneg_left h2 (pow_pos hg0 _).le
      _ = g ^ (5 + 3 * W) * B := by ring
  have k2 : g ^ (3 + 3 * W) ≤ g ^ (2 + 3 * Y) := by
    refine le_of_mul_le_mul_right ?_ hA
    calc g ^ (3 + 3 * W) * A ≤ g ^ (1 + 3 * Y) * B := h4
      _ ≤ g ^ (1 + 3 * Y) * (g * A) := mul_le_mul_of_nonneg_left h1 (pow_pos hg0 _).le
      _ = g ^ (2 + 3 * Y) * A := by ring
  have k3 := (pow_le_pow_iff_right₀ hg).1 k1
  have k4 := (pow_le_pow_iff_right₀ hg).1 k2
  omega

/-- Strictly monotone polynomials over the field that orient the system give a solution of the
equations in positive natural numbers. -/
theorem solves_of_kpoly (h : SysKPoly K (polySys E)) : ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E := by
  obtain ⟨δ, hδ, p, hp, ho⟩ := h
  obtain ⟨d, hdd⟩ : ∃ d : ℕ → ℕ, d = fun a => (p a).natDegree := ⟨_, rfl⟩
  obtain ⟨l, hll⟩ : ∃ l : ℕ → K, l = fun a => (p a).leadingCoeff := ⟨_, rfl⟩
  have hd : ∀ a, 0 < d a := fun a => by rw [hdd]; exact (kmono_facts hδ (hp a)).1
  have hl : ∀ a, 0 < l a := fun a => by rw [hll]; exact (kmono_facts hδ (hp a)).2
  have key : ∀ u v, (u, v) ∈ polySys E → (v.map d).prod ≤ (u.map d).prod ∧
      ((v.map d).prod = (u.map d).prod → leadW l d v ≤ leadW l d u) := fun u v huv => by
    rw [hdd, hll]
    exact deg_lead_of_drop hδ hp (ho _ huv)
  have d0 : d 0 = 1 := by
    have h1 : d 0 * (d 0 * (d 3 * 1)) ≤ d 3 * (d 0 * 1) := (key _ _ List.mem_cons_self).1
    have h2 : (d 0 * d 3) * d 0 ≤ (d 0 * d 3) * 1 := by
      calc (d 0 * d 3) * d 0 = d 0 * (d 0 * (d 3 * 1)) := by ring
        _ ≤ d 3 * (d 0 * 1) := h1
        _ = (d 0 * d 3) * 1 := by ring
    exact le_antisymm (Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos (hd 0) (hd 3))) (hd 0)
  have d4 : d 4 = 1 := by
    have h1 : d 6 * (d 5 * (d 4 * 1)) ≤ d 5 * (d 6 * 1) :=
      (key [5, 6] [6, 5, 4] (List.mem_cons_of_mem _ (mem_fewQ (by simp [fewQ])))).1
    have h2 : (d 5 * d 6) * d 4 ≤ (d 5 * d 6) * 1 := by
      calc (d 5 * d 6) * d 4 = d 6 * (d 5 * (d 4 * 1)) := by ring
        _ ≤ d 5 * (d 6 * 1) := h1
        _ = (d 5 * d 6) * 1 := by ring
    exact le_antisymm (Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos (hd 5) (hd 6))) (hd 4)
  have hw : ∀ w : List ℕ, ((w.map uv).map d).prod = (w.map fun k => d (uv k)).prod := fun w => by
    rw [List.map_map]
    rfl
  refine ⟨fun k => d (uv k), fun k => hd _, fun r hr => ?_, fun r hr => ?_⟩
  · -- the letter `o` has degree one and a leading coefficient of more than one
    have r1 := key _ _ (List.mem_cons_of_mem _ (mem_plusQ hr List.mem_cons_self))
    have r2 := key _ _ (List.mem_cons_of_mem _ (mem_plusQ hr (List.mem_cons_of_mem _ List.mem_cons_self)))
    have r3 := key _ _ (List.mem_cons_of_mem _ (mem_plusQ hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))))
    have r4 := key _ _ (List.mem_cons_of_mem _ (mem_plusQ hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))
    obtain ⟨W, hW⟩ : ∃ W, W = ((r.2.map uv).map d).prod := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = d (uv r.1) := ⟨_, rfl⟩
    have hW1 : 1 ≤ W := by
      rw [hW]
      exact prod_pos_map hd _
    have hY1 : 1 ≤ Y := by
      rw [hY]
      exact hd _
    have d3 : d 3 = 1 := by
      have h1 := r4.1
      simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons, List.prod_append, List.prod_nil]
        at h1
      rw [← hW, ← hY] at h1
      exact one_of_slope (hd 3) hY1 hW1 h1
    have e3 : ∀ y, (p 3).eval y = l 3 * y + (p 3).eval 0 := by
      have := (klinear_of_degree_one hδ (hp 3) (by have := d3; rwa [hdd] at this)).2
      rwa [hll]
    have hn := klinear_of_degree_one hδ (hp 0) (by have := d0; rwa [hdd] at this)
    have l0 : l 0 = 1 := by
      have h1 := (key _ _ List.mem_cons_self).2 (by
        show d 0 * (d 0 * (d 3 * 1)) = d 3 * (d 0 * 1)
        rw [d0, d3])
      have h2 : l 0 * (l 0 * (l 3 * 1 ^ d 3) ^ d 0) ^ d 0 ≤ l 3 * (l 0 * 1 ^ d 0) ^ d 3 := h1
      rw [d0, d3, one_pow, mul_one, pow_one, pow_one, mul_one, pow_one] at h2
      have h3 : (l 0 * l 3) * l 0 ≤ (l 0 * l 3) * 1 := by
        calc (l 0 * l 3) * l 0 = l 0 * (l 0 * l 3) := by ring
          _ ≤ l 3 * l 0 := h2
          _ = (l 0 * l 3) * 1 := by ring
      refine le_antisymm (le_of_mul_le_mul_left h3 (mul_pos (hl 0) (hl 3))) ?_
      rw [hll]
      exact hn.1
    have hg : 1 < l 3 := by
      have h1 := ho _ List.mem_cons_self 0 le_rfl
      have h2 : (p 0).eval ((p 0).eval ((p 3).eval 0)) + δ ≤ (p 3).eval ((p 0).eval 0) := h1
      have e0 : ∀ y, (p 0).eval y = y + (p 0).eval 0 := fun y => by
        have h3 := hn.2 y
        have h4 : (p 0).leadingCoeff = 1 := by
          have := l0
          rwa [hll] at this
        rwa [h4, one_mul] at h3
      have hα : 0 ≤ (p 0).eval 0 := (hp 0).1 0 le_rfl
      rw [e0 ((p 0).eval ((p 3).eval 0)), e0 ((p 3).eval 0), e3 ((p 0).eval 0)] at h2
      by_contra h5
      have h6 := mul_le_mul_of_nonneg_right (not_lt.1 h5) hα
      linarith
    have hA : 0 < leadW l d (r.2.map uv) * l (uv r.1) ^ W := mul_pos (leadW_pos hl d _) (pow_pos (hl _) _)
    have hB : 0 < l (uv r.1) * leadW l d (r.2.map uv) ^ Y := mul_pos (hl _) (pow_pos (leadW_pos hl d _) _)
    have q1 := r1.2 (by
      simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons, List.prod_append, List.prod_nil]
      rw [d3]
      ring)
    have q2 := r2.2 (by
      simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons, List.prod_append, List.prod_nil]
      rw [d3]
      ring)
    have q3 := r3.2 (by
      simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons, List.prod_append, List.prod_nil]
      rw [d3]
      ring)
    have q4 := r4.2 (by
      simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons, List.prod_append, List.prod_nil]
      rw [d3]
      ring)
    simp only [leadW, leadW_append, ← hW, ← hY, d3, pow_one, one_pow, mul_one] at q1 q2 q3 q4
    show d (uv r.1) = 1 + (r.2.map fun k => d (uv k)).prod
    rw [← hw, ← hW, ← hY]
    refine succ_of_leads hg hA hB q1 q2 ?_ ?_
    · calc l 3 ^ (3 * Y) * (l (uv r.1) * leadW l d (r.2.map uv) ^ Y) =
            l (uv r.1) * (l 3 * (l 3 * (l 3 * leadW l d (r.2.map uv)))) ^ Y := by
            rw [mul_pow, mul_pow, mul_pow, pow_mul]
            ring
        _ ≤ _ := q3
        _ = l 3 ^ (4 + 3 * W) * (leadW l d (r.2.map uv) * l (uv r.1) ^ W) := by
            rw [mul_pow, mul_pow, mul_pow, pow_add, pow_mul]
            ring
    · calc l 3 ^ (3 + 3 * W) * (leadW l d (r.2.map uv) * l (uv r.1) ^ W) =
            l 3 * (l 3 * (l 3 * (leadW l d (r.2.map uv) * (l 3 * (l 3 * (l 3 * l (uv r.1)))) ^ W))) := by
            rw [mul_pow, mul_pow, mul_pow, pow_add, pow_mul]
            ring
        _ ≤ _ := q4
        _ = l 3 ^ (1 + 3 * Y) * (l (uv r.1) * leadW l d (r.2.map uv) ^ Y) := by
            rw [mul_pow, mul_pow, mul_pow, pow_add, pow_mul]
            ring
  · have r1 := (key _ _ (List.mem_cons_of_mem _ (mem_monoQ hr List.mem_cons_self))).1
    have r2 := (key _ _ (List.mem_cons_of_mem _ (mem_monoQ hr (List.mem_cons_of_mem _ List.mem_cons_self)))).1
    rw [List.map_cons, List.prod_cons, d4, one_mul] at r1 r2
    rw [← hw, ← hw]
    exact le_antisymm r2 r1

end PolySystem

/-! ## From a solution to polynomials -/

section PolyModel

variable {E : Eqs} {μ : ℕ → ℕ}

/-- The functions on the numbers of at least two: a multiple for `o` and `a`, a shift for `e`, `c` and `n`, a
power for an unknown. -/
def powF {R : Type*} [Semiring R] (μ : ℕ → ℕ) (a : ℕ) (x : R) : R :=
  if a = 0 then x + 1 else if a = 3 then 4 * x else if a = 4 then x + 1 else if a = 5 then 2 * x
    else if a = 6 then x + 3 else if 7 ≤ a then x ^ μ (a - 7) else x

/-- The value of a word. -/
def powV {R : Type*} [Semiring R] (μ : ℕ → ℕ) : List ℕ → R → R
  | [], x => x
  | a :: w, x => powF μ a (powV μ w x)

theorem powV_append {R : Type*} [Semiring R] (u v : List ℕ) (x : R) :
    powV μ (u ++ v) x = powV μ u (powV μ v x) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    show powF μ a (powV μ (u ++ v) x) = powF μ a (powV μ u (powV μ v x))
    rw [ih]

theorem powF_uv {R : Type*} [Semiring R] (k : ℕ) (x : R) : powF μ (uv k) x = x ^ μ k := by
  unfold powF uv
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), Nat.add_sub_cancel_left]

theorem powV_uv {R : Type*} [Semiring R] (w : List ℕ) (x : R) :
    powV μ (w.map uv) x = x ^ (w.map μ).prod := by
  induction w with
  | nil =>
    show x = x ^ (List.map μ []).prod
    rw [List.map_nil, List.prod_nil, pow_one]
  | cons k w ih =>
    show powF μ (uv k) (powV μ (w.map uv) x) = _
    rw [ih, powF_uv, ← pow_mul, List.map_cons, List.prod_cons, mul_comm]

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]

theorem powF_facts (hμ : ∀ k, 1 ≤ μ k) (a : ℕ) : (∀ x : R, 2 ≤ x → 2 ≤ powF μ a x) ∧
    ∀ x y : R, 2 ≤ x → x + 1 ≤ y → powF μ a x + 1 ≤ powF μ a y := by
  have h0 : (0 : R) ≤ 2 := zero_le_two
  have h12 : (1 : R) ≤ 2 := one_le_two
  have hp : ∀ (n : ℕ) (x y : R), 1 ≤ n → 2 ≤ x → x + 1 ≤ y → x ^ n + 1 ≤ y ^ n := by
    intro n x y hn hx hy
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hx0 : 0 ≤ x := h0.trans hx
    have h1 : 1 ≤ x := h12.trans hx
    have h2 : x ≤ y := (le_add_of_nonneg_right zero_le_one).trans hy
    calc x ^ (k + 1) + 1 ≤ x ^ (k + 1) + x ^ k := add_le_add le_rfl (one_le_pow₀ h1)
      _ = x ^ k * (x + 1) := by rw [pow_succ, mul_add, mul_one]
      _ ≤ y ^ k * y := mul_le_mul (pow_le_pow_left₀ hx0 h2 k) hy (add_nonneg hx0 zero_le_one)
        (pow_nonneg (hx0.trans h2) k)
      _ = y ^ (k + 1) := (pow_succ y k).symm
  unfold powF
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact ⟨fun x hx => hx.trans (le_add_of_nonneg_right zero_le_one), fun x y _ h => add_le_add h le_rfl⟩
  · refine ⟨fun x hx => ?_, fun x y hx h => ?_⟩
    · have : (1 : R) * 2 ≤ 4 * x := mul_le_mul (by norm_num) hx h0 (by norm_num)
      rwa [one_mul] at this
    · calc 4 * x + 1 ≤ 4 * x + 4 := add_le_add le_rfl (by norm_num)
        _ = 4 * (x + 1) := by ring
        _ ≤ 4 * y := mul_le_mul_of_nonneg_left h (by norm_num)
  · exact ⟨fun x hx => hx.trans (le_add_of_nonneg_right zero_le_one), fun x y _ h => add_le_add h le_rfl⟩
  · refine ⟨fun x hx => ?_, fun x y hx h => ?_⟩
    · have : (1 : R) * 2 ≤ 2 * x := mul_le_mul h12 hx h0 h0
      rwa [one_mul] at this
    · calc 2 * x + 1 ≤ 2 * x + 2 := add_le_add le_rfl h12
        _ = 2 * (x + 1) := by ring
        _ ≤ 2 * y := mul_le_mul_of_nonneg_left h h0
  · refine ⟨fun x hx => hx.trans (le_add_of_nonneg_right (by norm_num)), fun x y _ h => ?_⟩
    calc x + 3 + 1 = x + 1 + 3 := by ring
      _ ≤ y + 3 := add_le_add h le_rfl
  · refine ⟨fun x hx => ?_, fun x y hx h => hp _ x y (hμ _) hx h⟩
    exact hx.trans (le_self_pow₀ (h12.trans hx) (Nat.one_le_iff_ne_zero.1 (hμ _)))
  · exact ⟨fun x hx => hx, fun x y _ h => h⟩

theorem powV_ge (hμ : ∀ k, 1 ≤ μ k) (w : List ℕ) {x : R} (hx : 2 ≤ x) : 2 ≤ powV μ w x := by
  induction w with
  | nil => exact hx
  | cons a w ih => exact (powF_facts hμ a).1 _ ih

theorem powV_ctx (hμ : ∀ k, 1 ≤ μ k) (w : List ℕ) {x y : R} (hx : 2 ≤ x) (h : x + 1 ≤ y) :
    powV μ w x + 1 ≤ powV μ w y := by
  induction w with
  | nil => exact h
  | cons a w ih => exact (powF_facts hμ a).2 _ _ (powV_ge hμ w hx) ih

/-- The rules without an equation `u = w` are lowered by at least one. -/
theorem pow_low (hμ : ∀ k, 1 ≤ μ k) (h1 : ∀ r ∈ E.1, μ r.1 = 1 + (r.2.map μ).prod) {ρ : List ℕ × List ℕ}
    (h : ρ = ([3, 0], [0, 0, 3]) ∨ ρ ∈ fewQ ∨ (∃ k, ρ = ([3, uv k], [])) ∨ ∃ r ∈ E.1, ρ ∈ plusQ r)
    {x : R} (hx : 2 ≤ x) : powV μ ρ.2 x + 1 ≤ powV μ ρ.1 x := by
  have f0 : ∀ y : R, powF μ 0 y = y + 1 := fun y => rfl
  have f3 : ∀ y : R, powF μ 3 y = 4 * y := fun y => rfl
  have f4 : ∀ y : R, powF μ 4 y = y + 1 := fun y => rfl
  have f5 : ∀ y : R, powF μ 5 y = 2 * y := fun y => rfl
  have f6 : ∀ y : R, powF μ 6 y = y + 3 := fun y => rfl
  have h0 : (0 : R) ≤ x := zero_le_two.trans hx
  have h1x : (1 : R) ≤ x := one_le_two.trans hx
  have big : ∀ y : R, 1 ≤ y → y + 1 ≤ 4 * y := fun y hy => by
    calc y + 1 ≤ y + y := add_le_add le_rfl hy
      _ ≤ y + y + (y + y) := le_add_of_nonneg_right (add_nonneg (zero_le_one.trans hy) (zero_le_one.trans hy))
      _ = 4 * y := by ring
  rcases h with rfl | h | ⟨k, rfl⟩ | ⟨r, hr, h⟩
  · show powF μ 0 (powF μ 0 (powF μ 3 x)) + 1 ≤ powF μ 3 (powF μ 0 x)
    rw [f3, f0, f0, f0, f3]
    calc 4 * x + 1 + 1 + 1 ≤ 4 * x + 1 + 1 + 1 + 1 := le_add_of_nonneg_right zero_le_one
      _ = 4 * (x + 1) := by ring
  · simp only [fewQ, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · show x + 1 ≤ powF μ 3 x
      rw [f3]
      exact big x h1x
    · show x + 1 ≤ powF μ 4 x
      rw [f4]
    · show x + 1 ≤ powF μ 3 (powF μ 5 x)
      rw [f3, f5]
      refine (big x h1x).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      calc x ≤ x + x := le_add_of_nonneg_right h0
        _ = 2 * x := by ring
    · show x + 1 ≤ powF μ 3 (powF μ 6 x)
      rw [f3, f6]
      exact (big x h1x).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (by norm_num))
    · show powF μ 6 (powF μ 5 (powF μ 4 x)) + 1 ≤ powF μ 5 (powF μ 6 x)
      rw [f4, f5, f6, f6, f5]
      refine le_of_eq ?_
      ring
  · show x + 1 ≤ powF μ 3 (powF μ (uv k) x)
    rw [f3, powF_uv]
    exact (big x h1x).trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ h1x (Nat.one_le_iff_ne_zero.1 (hμ k))) (by norm_num))
  · obtain ⟨W, hW⟩ : ∃ W, W = (r.2.map μ).prod := ⟨_, rfl⟩
    have hY := h1 r hr
    rw [← hW] at hY
    have ho : ∀ n : ℕ, (1 : R) ≤ x ^ n := fun n => one_le_pow₀ h1x
    simp only [plusQ, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · simp only [powV, powV_append, powV_uv, powF_uv, f3, ← hW, hY, ← pow_mul]
      rw [mul_comm W]
      exact big _ (ho _)
    · simp only [powV, powV_append, powV_uv, powF_uv, f3, ← hW, hY, ← pow_mul]
      rw [mul_comm W]
      exact big _ (ho _)
    · simp only [powV, powV_append, powV_uv, powF_uv, f3, ← hW, hY]
      have hz : (1 : R) ≤ (4 * (4 * (4 * x ^ (1 + W)))) ^ W := by
        refine one_le_pow₀ ?_
        calc (1 : R) ≤ x ^ (1 + W) := ho _
          _ ≤ 64 * x ^ (1 + W) := le_mul_of_one_le_left (zero_le_one.trans (ho _)) (by norm_num)
          _ = _ := by ring
      have e : (4 * (4 * (4 * x ^ W))) ^ (1 + W) = 64 * (4 * (4 * (4 * x ^ (1 + W)))) ^ W := by
        have e1 : (4 : R) * (4 * (4 * x ^ W)) = 64 * x ^ W := by ring
        have e2 : (4 : R) * (4 * (4 * x ^ (1 + W))) = 64 * x ^ (1 + W) := by ring
        rw [e1, e2, mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_one, mul_comm W]
        ring
      rw [e]
      refine (big _ ?_).trans (le_of_eq (by ring))
      exact hz.trans (le_mul_of_one_le_left (zero_le_one.trans hz) (by norm_num))
    · simp only [powV, powV_append, powV_uv, powF_uv, f3, ← hW, hY]
      have hz : (1 : R) ≤ (4 * (4 * (4 * x ^ (1 + W)))) ^ W := by
        refine one_le_pow₀ ?_
        calc (1 : R) ≤ x ^ (1 + W) := ho _
          _ ≤ 64 * x ^ (1 + W) := le_mul_of_one_le_left (zero_le_one.trans (ho _)) (by norm_num)
          _ = _ := by ring
      have e : (4 * (4 * (4 * x ^ W))) ^ (1 + W) = 64 * (4 * (4 * (4 * x ^ (1 + W)))) ^ W := by
        have e1 : (4 : R) * (4 * (4 * x ^ W)) = 64 * x ^ W := by ring
        have e2 : (4 : R) * (4 * (4 * x ^ (1 + W))) = 64 * x ^ (1 + W) := by ring
        rw [e1, e2, mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_one, mul_comm W]
        ring
      rw [e]
      have h64 : (4 : R) * (4 * (4 * (4 * (4 * (4 * x ^ (1 + W)))) ^ W)) =
          64 * (4 * (4 * (4 * x ^ (1 + W)))) ^ W := by ring
      rw [h64]
      exact big _ (hz.trans (le_mul_of_one_le_left (zero_le_one.trans hz) (by norm_num)))

omit [IsStrictOrderedRing R] in
theorem pow_low_mono {r : List ℕ × List ℕ} (h : (r.1.map μ).prod = (r.2.map μ).prod) {ρ : List ℕ × List ℕ}
    (hρ : ρ ∈ monoQ r) (x : R) : powV μ ρ.2 x + 1 ≤ powV μ ρ.1 x := by
  simp only [monoQ, List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl
  · show powV μ (r.2.map uv) x + 1 ≤ powV μ (r.1.map uv) x + 1
    rw [powV_uv, powV_uv, h]
  · show powV μ (r.1.map uv) x + 1 ≤ powV μ (r.2.map uv) x + 1
    rw [powV_uv, powV_uv, h]

end PolyModel

section PolyBack

variable {E : Eqs} {μ : ℕ → ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The polynomials of a solution, after a shift by two. -/
noncomputable def powP (μ : ℕ → ℕ) (a : ℕ) : K[X] := powF μ a (X + C 2) - C 2

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem powP_eval (a : ℕ) (x : K) : (powP μ a : K[X]).eval x = powF μ a (x + 2) - 2 := by
  have h4 : ((4 : K[X])).eval x = 4 := by
    have : (4 : K[X]) = C 4 := rfl
    rw [this, eval_C]
  have h2 : ((2 : K[X])).eval x = 2 := by
    have : (2 : K[X]) = C 2 := rfl
    rw [this, eval_C]
  have h3 : ((3 : K[X])).eval x = 3 := by
    have : (3 : K[X]) = C 3 := rfl
    rw [this, eval_C]
  unfold powP powF
  rw [eval_sub, eval_C]
  split_ifs <;> simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, h2, h3, h4]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem powP_kval (w : List ℕ) (x : K) :
    kval (fun a y => (powP μ a : K[X]).eval y) w x + 2 = powV μ w (x + 2) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show (powP μ a : K[X]).eval (kval (fun a y => (powP μ a : K[X]).eval y) w x) + 2 = powF μ a (powV μ w (x + 2))
    rw [powP_eval, ih, sub_add_cancel]

/-- A solution in positive natural numbers gives polynomials over the field that orient the system. -/
theorem kpoly_of_solves (hμ : ∀ k, 1 ≤ μ k) (h : Solves μ E) : SysKPoly K (polySys E) := by
  refine ⟨1, one_pos, powP μ, fun a => ⟨fun x hx => ?_, fun x y hx hxy => ?_⟩, fun ρ hρ x hx => ?_⟩
  · show 0 ≤ (powP μ a : K[X]).eval x
    rw [powP_eval]
    have := (powF_facts (R := K) hμ a).1 (x + 2) (by linarith)
    linarith
  · show (powP μ a : K[X]).eval x + 1 ≤ (powP μ a : K[X]).eval y
    rw [powP_eval, powP_eval]
    have := (powF_facts (R := K) hμ a).2 (x + 2) (y + 2) (by linarith) (by linarith)
    linarith
  · have h2 : (2 : K) ≤ x + 2 := by linarith
    have e1 := powP_kval (μ := μ) (K := K) ρ.1 x
    have e2 := powP_kval (μ := μ) (K := K) ρ.2 x
    have h3 : powV μ ρ.2 (x + 2) + 1 ≤ powV μ ρ.1 (x + 2) := by
      rcases List.mem_cons.1 hρ with h4 | h4
      · exact pow_low hμ h.1 (Or.inl h4) h2
      rcases cases_linSys h4 with h5 | h5 | h5 | ⟨r, hr, h5⟩
      · exact pow_low hμ h.1 (Or.inr (Or.inl h5)) h2
      · exact pow_low hμ h.1 (Or.inr (Or.inr (Or.inl h5))) h2
      · exact pow_low hμ h.1 (Or.inr (Or.inr (Or.inr h5))) h2
      · exact pow_low_mono (h.2 r hr) h5 _
    linarith

end PolyBack

/-! ## Termination and the undecidability -/

section PolyEnd

variable {E : Eqs} {μ : ℕ → ℕ}

/-- The system terminates if the equations `y = 1 + w` alone have a solution in positive numbers. -/
theorem polySys_terminates (hμ : ∀ k, 1 ≤ μ k) (h : ∀ r ∈ E.1, μ r.1 = 1 + (r.2.map μ).prod) :
    StrTerminates (polySys E) := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·))
    fun w : List ℕ => (pot w, powV μ w (2 : ℕ))) ?_
    (InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt))
  intro v u hvu
  obtain ⟨x, y, ρ, hρ, rfl, rfl⟩ := hvu
  show Prod.Lex (· < ·) (· < ·) (pot (x ++ (ρ.2 ++ y)), powV μ (x ++ (ρ.2 ++ y)) (2 : ℕ))
    (pot (x ++ (ρ.1 ++ y)), powV μ (x ++ (ρ.1 ++ y)) (2 : ℕ))
  rw [Prod.lex_def]
  have low : (ρ = ([3, 0], [0, 0, 3]) ∨ ρ ∈ fewQ ∨ (∃ k, ρ = ([3, uv k], [])) ∨ ∃ r ∈ E.1, ρ ∈ plusQ r) →
      cnt (wt 5) ρ.2 ≤ cnt (wt 5) ρ.1 → cnt (wt 6) ρ.2 ≤ cnt (wt 6) ρ.1 → pot ρ.2 ≤ pot ρ.1 →
      pot (x ++ (ρ.2 ++ y)) < pot (x ++ (ρ.1 ++ y)) ∨ pot (x ++ (ρ.2 ++ y)) = pot (x ++ (ρ.1 ++ y)) ∧
        powV μ (x ++ (ρ.2 ++ y)) (2 : ℕ) < powV μ (x ++ (ρ.1 ++ y)) (2 : ℕ) := by
    intro h1 h2 h3 h4
    have h5 := (pot_ctx h2 h3 x y).1 h4
    rcases Nat.lt_or_eq_of_le h5 with h6 | h6
    · exact Or.inl h6
    · refine Or.inr ⟨h6, ?_⟩
      have h7 : 2 ≤ powV μ y (2 : ℕ) := powV_ge hμ y le_rfl
      rw [powV_append, powV_append, powV_append x, powV_append ρ.1]
      exact powV_ctx hμ x (powV_ge hμ ρ.2 h7) (pow_low hμ h h1 h7)
  rcases List.mem_cons.1 hρ with rfl | hρ
  · exact low (Or.inl rfl) (by decide) (by decide) (by decide)
  rcases cases_linSys hρ with h1 | ⟨k, rfl⟩ | ⟨r, hr, h1⟩ | ⟨r, _, h1⟩
  · have h2 : ρ = ([3, 0], [0, 0, 3]) ∨ ρ ∈ fewQ ∨ (∃ k, ρ = ([3, uv k], [])) ∨ ∃ r ∈ E.1, ρ ∈ plusQ r :=
      Or.inr (Or.inl h1)
    simp only [fewQ, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl
    all_goals exact low h2 (by decide) (by decide) (by decide)
  · refine low (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))) ?_ ?_ ?_
    · show 0 ≤ _
      exact Nat.zero_le _
    · show 0 ≤ _
      exact Nat.zero_le _
    · show 0 ≤ _
      exact Nat.zero_le _
  · have hq : ∀ a ∈ ρ.2, a ≠ 4 ∧ a ≠ 5 ∧ a ≠ 6 := fun a ha => by
      have hu := quiet_uv r.2 a
      simp only [plusQ, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl
      all_goals
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
        unfold uv at ha hu
      · rcases ha with ha | ha
        · omega
        · exact hu ha
      · rcases ha with ha | ha
        · exact hu ha
        · omega
      · rcases ha with ha | ha | ha | ha | ha
        · omega
        · omega
        · omega
        · omega
        · exact hu ha
      · rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
        · omega
        · omega
        · omega
        · exact hu ha
        · omega
        · omega
        · omega
        · omega
    obtain ⟨q5, q6, q0⟩ := quiet hq
    exact low (Or.inr (Or.inr (Or.inr ⟨r, hr, h1⟩))) (by rw [q5]; exact Nat.zero_le _)
      (by rw [q6]; exact Nat.zero_le _) (by rw [q0]; exact Nat.zero_le _)
  · refine Or.inl ?_
    have key : ∀ u w : List ℕ, pot (x ++ (w.map uv ++ y)) < pot (x ++ ((4 :: u.map uv) ++ y)) := fun u w => by
      obtain ⟨a5, a6, a0⟩ := quiet (quiet_uv w)
      obtain ⟨b5, _, b0⟩ := quiet (quiet_uv u)
      refine (pot_ctx (by rw [a5]; exact Nat.zero_le _) (by rw [a6]; exact Nat.zero_le _) x y).2 ?_
      rw [a0]
      unfold pot
      rw [cnt_cons]
      show 0 < 1 + cnt (wt 4) (u.map uv) + _
      omega
    simp only [monoQ, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl
    · exact key r.1 r.2
    · exact key r.2 r.1

theorem polySys_primrec : Primrec polySys := Primrec.list_cons.comp (Primrec.const _) linSys_primrec

/-- The hypothesis is Matiyasevich's theorem. For the rational numbers, the real numbers and each
other field of this kind no computable function decides, for the finite terminating string rewriting systems,
if strictly monotone polynomials over the field orient all rules. -/
theorem not_computable_field_polynomials (matiyasevich : ¬ ComputablePred (SolvablePos ℕ)) (K : Type*)
    [NormedField K] [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ rs, StrTerminates rs → (f rs = true ↔ SysKPoly K rs) := by
  rintro ⟨f, hf, h⟩
  refine matiyasevich (ComputablePred.computable_iff.2 ⟨fun p => f (polySys (chainE p)),
    hf.comp (polySys_primrec.comp chainE_primrec).to_comp, ?_⟩)
  funext p
  have ht := polySys_terminates (allV_pos fun _ => le_rfl) (chainE_plus p)
  refine propext ⟨fun hs => (h _ ht).2 ?_, fun hf' => ?_⟩
  · obtain ⟨μ, hμ, h1⟩ := (chainE_solvable p).2 hs
    exact kpoly_of_solves hμ h1
  · exact (chainE_solvable p).1 (solves_of_kpoly ((h _ ht).1 hf'))

theorem not_computable_rational_polynomials (matiyasevich : ¬ ComputablePred (SolvablePos ℕ)) :
    (¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ rs, StrTerminates rs → (f rs = true ↔ SysKPoly ℚ rs)) ∧
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ rs, StrTerminates rs → (f rs = true ↔ SysKPoly ℝ rs) :=
  ⟨not_computable_field_polynomials matiyasevich ℚ, not_computable_field_polynomials matiyasevich ℝ⟩

end PolyEnd

end ObservationBoundary.Meta.MatrixTermination
