/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.TwoExponentialRules
import ObservationBoundary.Meta.MatrixTermination.TwoRulePolynomials
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

set_option autoImplicit false

/-!
# Two string rules and polynomials that keep the natural numbers

A polynomial interpretation over the natural numbers gives each letter a strictly monotone function on the
natural numbers that is defined by a polynomial with real coefficients. For large `N` the polynomial
`p (x + N) - N` is strictly monotone on the nonnegative real numbers. So the theorem on the two rules `tie1` and
`tie2` over the real numbers holds for these interpretations.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Polynomial

section Shift

variable {g : ℕ → ℕ} {p : ℝ[X]}

/-- A polynomial that gives a strictly monotone function on the natural numbers has at least the slope one for
large real arguments. -/
theorem slope_ge (hg : StrictMono g) (hp : ∀ n : ℕ, (g n : ℝ) = p.eval (n : ℝ)) :
    ∃ Y : ℝ, ∀ x y, Y ≤ x → x ≤ y → y - x ≤ p.eval y - p.eval x := by
  obtain ⟨hd, hl⟩ := poly_facts hg hp
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, ∀ x, Y ≤ x → 1 ≤ p.derivative.eval x := by
    by_cases h1 : p.natDegree = 1
    · obtain ⟨c, b, hc, _, h3⟩ := linear_of_degree_one hg hp h1
      obtain ⟨r, s, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one h1.le
      have hr : (C r * X + C s : ℝ[X]).leadingCoeff = r := by
        rw [leadingCoeff, h1, coeff_add, coeff_C_mul, coeff_X_one, coeff_C_succ, mul_one, add_zero]
      refine ⟨0, fun x _ => ?_⟩
      rw [derivative_add, derivative_C_mul, derivative_X, derivative_C, mul_one, add_zero, eval_C, ← hr, h3]
      exact Nat.one_le_cast.2 hc
    · have d1 : p.derivative.degree = ((p.natDegree - 1 : ℕ) : WithBot ℕ) := degree_derivative_eq p hd
      have d2 : p.derivative.natDegree = p.natDegree - 1 := natDegree_eq_of_degree_eq_some d1
      have l1 : 0 ≤ p.derivative.leadingCoeff := by
        rw [leadingCoeff, d2, coeff_derivative, Nat.sub_add_cancel hd]
        exact mul_nonneg hl.le (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      have d3 : 0 < p.derivative.degree := natDegree_pos_iff_degree_pos.1 (by omega)
      exact Filter.eventually_atTop.1
        ((p.derivative.tendsto_atTop_of_leadingCoeff_nonneg d3 l1).eventually_ge_atTop 1)
  refine ⟨Y, fun x y hx hxy => ?_⟩
  have h5 := (convex_Ici Y).mul_sub_le_image_sub_of_le_deriv (f := fun x => p.eval x)
    p.continuous.continuousOn p.differentiable.differentiableOn (C := 1) (fun z hz => by
      rw [Polynomial.deriv]
      exact hY z (interior_subset hz)) x hx y (hx.trans hxy) hxy
  rwa [one_mul] at h5

/-- The polynomial `p (x + N) - N`. -/
noncomputable def shiftP (N : ℕ) (p : ℝ[X]) : ℝ[X] := p.comp (X + C (N : ℝ)) - C (N : ℝ)

theorem shiftP_eval (N : ℕ) (p : ℝ[X]) (x : ℝ) : (shiftP N p).eval x = p.eval (x + N) - N := by
  rw [shiftP, eval_sub, eval_comp, eval_add, eval_X, eval_C]

theorem shiftP_kmono (hg : StrictMono g) (hp : ∀ n : ℕ, (g n : ℝ) = p.eval (n : ℝ)) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → KMono (1 : ℝ) fun x => (shiftP N p).eval x := by
  obtain ⟨Y, hY⟩ := slope_ge hg hp
  obtain ⟨N0, hN0⟩ := exists_nat_ge Y
  refine ⟨N0, fun N hN => ?_⟩
  have h1 : Y ≤ (N : ℝ) := hN0.trans (Nat.cast_le.2 hN)
  have h2 : (N : ℝ) ≤ p.eval (N : ℝ) := by
    rw [← hp]
    exact Nat.cast_le.2 hg.le_apply
  refine ⟨fun x hx => ?_, fun x y hx hxy => ?_⟩
  · show 0 ≤ (shiftP N p).eval x
    rw [shiftP_eval]
    have h3 := hY (N : ℝ) (x + N) h1 (by linarith)
    linarith
  · show (shiftP N p).eval x + 1 ≤ (shiftP N p).eval y
    rw [shiftP_eval, shiftP_eval]
    have h3 := hY (x + N) (y + N) (by linarith) (by linarith)
    linarith

end Shift

section NaturalTie

/-- Strictly monotone functions on the natural numbers that are given by polynomials with real
coefficients, that raise the value of neither rule of a list of equations and lower it for one rule and one
argument, give a solution of the equations in positive natural numbers. -/
theorem solves_of_polyRemoves {E : Eqs} (h : PolyRemoves (tieSys E)) :
    ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E := by
  obtain ⟨f, hf, hw, σ, hσ, x0, hlt⟩ := h
  have hm : ∀ a, StrictMono (f a) := fun a => (hf a).1
  choose p hp using fun a => (hf a).2
  choose Y hY using fun a => shiftP_kmono (hm a) (hp a)
  obtain ⟨L, hL⟩ : ∃ L : List ℕ, ∀ ρ ∈ tieSys E, (∀ z ∈ ρ.1, z ∈ L) ∧ ∀ z ∈ ρ.2, z ∈ L :=
    ⟨(tieSys E).flatMap fun ρ => ρ.1 ++ ρ.2, fun ρ hρ =>
      ⟨fun z hz => List.mem_flatMap.2 ⟨ρ, hρ, List.mem_append_left _ hz⟩,
        fun z hz => List.mem_flatMap.2 ⟨ρ, hρ, List.mem_append_right _ hz⟩⟩⟩
  obtain ⟨N, hN⟩ := common_bound (P := fun z N => KMono (1 : ℝ) fun x => (shiftP N (p z)).eval x) L
    fun z _ => ⟨Y z, hY z⟩
  let q : ℕ → ℝ[X] := fun a => if a ∈ L then shiftP N (p a) else X
  have hq : ∀ a, KMono (1 : ℝ) fun x => (q a).eval x := fun a => by
    by_cases ha : a ∈ L
    · have e1 : q a = shiftP N (p a) := if_pos ha
      rw [e1]
      exact hN a ha N le_rfl
    · have e1 : q a = X := if_neg ha
      rw [e1]
      refine ⟨fun x hx => ?_, fun x y _ hxy => ?_⟩
      · show 0 ≤ (X : ℝ[X]).eval x
        rwa [eval_X]
      · show (X : ℝ[X]).eval x + 1 ≤ (X : ℝ[X]).eval y
        rwa [eval_X, eval_X]
  have val : ∀ w : List ℕ, (∀ z ∈ w, z ∈ L) → ∀ n : ℕ,
      kval (fun a y => (q a).eval y) w (n : ℝ) = ((wval f w (n + N) : ℕ) : ℝ) - N := by
    intro w hwL n
    induction w with
    | nil =>
      show (n : ℝ) = ((n + N : ℕ) : ℝ) - N
      rw [Nat.cast_add]
      ring
    | cons a w ih =>
      have e1 : q a = shiftP N (p a) := if_pos (hwL a List.mem_cons_self)
      show (q a).eval (kval (fun a y => (q a).eval y) w (n : ℝ)) = ((f a (wval f w (n + N)) : ℕ) : ℝ) - N
      rw [ih fun z hz => hwL z (List.mem_cons_of_mem _ hz), e1, shiftP_eval, sub_add_cancel, ← hp]
  -- one rule is strict for an argument of at least `N`
  obtain ⟨n, hn, hlt'⟩ : ∃ n, N ≤ n ∧ wval f σ.2 n < wval f σ.1 n := by
    by_contra hno
    have h1 : ∀ n, N ≤ n → wval f σ.2 n = wval f σ.1 n := fun n hn =>
      le_antisymm (hw σ hσ n) (not_lt.1 fun h => hno ⟨n, hn, h⟩)
    have h2 : wpoly p σ.2 = wpoly p σ.1 := by
      refine eq_of_infinite_eval_eq _ _
        (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + N : ℕ) : ℝ)) (fun a b hab => ?_) fun n => ?_)
      · have h3 : a + N = b + N := Nat.cast_injective (R := ℝ) hab
        omega
      · show (wpoly p σ.2).eval (((n + N : ℕ) : ℝ)) = (wpoly p σ.1).eval (((n + N : ℕ) : ℝ))
        rw [← wpoly_eval hp, ← wpoly_eval hp, h1 _ (Nat.le_add_left _ _)]
    have h3 : ((wval f σ.2 x0 : ℕ) : ℝ) = ((wval f σ.1 x0 : ℕ) : ℝ) := by
      rw [wpoly_eval hp, wpoly_eval hp, h2]
    exact hlt.ne (Nat.cast_injective h3)
  obtain ⟨m, hm1, h3⟩ := solves_of_tie (K := ℝ) (twice_pure E) (twice_plus E) (p := q) one_pos hq
    (fun ρ hρ B => by
      obtain ⟨n, hn⟩ := exists_nat_ge B
      refine ⟨(n : ℝ), hn, Nat.cast_nonneg _, ?_⟩
      rw [val _ (hL ρ hρ).2, val _ (hL ρ hρ).1]
      have h4 : ((wval f ρ.2 (n + N) : ℕ) : ℝ) ≤ ((wval f ρ.1 (n + N) : ℕ) : ℝ) := Nat.cast_le.2 (hw ρ hρ _)
      linarith)
    ⟨σ, hσ, ((n - N : ℕ) : ℝ), Nat.cast_nonneg _, by
      rw [val _ (hL σ hσ).2, val _ (hL σ hσ).1, Nat.sub_add_cancel hn]
      have h4 : ((wval f σ.2 n : ℕ) : ℝ) < ((wval f σ.1 n : ℕ) : ℝ) := Nat.cast_lt.2 hlt'
      linarith⟩
  exact solves_toE.1 ⟨m, hm1, solves_twice.1 h3⟩

/-- A polynomial interpretation over the natural numbers orients the two rules of a list of equations if and
only if the equations have a solution in positive natural numbers. The same holds for the orientation of one of
the two rules with a weak orientation of the other rule. -/
theorem tie_poly_iff (E : Eqs) :
    (PolyOriented (tieSys E) ↔ ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) ∧
    (PolyRemoves (tieSys E) ↔ ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) := by
  have h1 : PolyOriented (tieSys E) → PolyRemoves (tieSys E) := polyRemoves_of_poly (List.cons_ne_nil _ _)
  have h2 : (∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) → PolyOriented (tieSys E) := fun h =>
    polyOriented_of_nat (natTie_of_solves h)
  exact ⟨⟨fun h => solves_of_polyRemoves (h1 h), h2⟩, solves_of_polyRemoves, fun h => h1 (h2 h)⟩

end NaturalTie

end ObservationBoundary.Meta.MatrixTermination
