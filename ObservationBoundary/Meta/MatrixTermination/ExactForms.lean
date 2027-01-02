/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.RunPolynomial
import ObservationBoundary.Meta.MatrixTermination.RunReduction
import ObservationBoundary.Meta.MatrixTermination.RunArcticRemoval
import ObservationBoundary.Meta.MatrixTermination.GeneralEquations

set_option autoImplicit false

/-!
# Statements with the full scope of the paper

This file has the statements of the paper whose scope is wider than the scope of the earlier theorems: the front matrix
of an orientation with its name, the interpretation of a finished run for each set of strict coordinates, the first cell
of a run, polynomials with natural coefficients for all three domains, relative termination, one fixed system for all
classes of matrix and arctic interpretations, and one fixed alphabet for the systems that terminate.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix Polynomial ArcticInterpretation

/-! ## The front matrix -/

/-- The front matrix. The matrix of the first argument of the symbol `b` in an orientation has a nonzero entry
and is idempotent. Each closed symbol keeps its row space, and each equation holds behind it. -/
theorem front_matB {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
    [Archimedean R] {D : ℕ} {J : Set (Fin D)} {δ : R} (hδ : 0 < δ) {ss : List ℕ} {E : List (Equation ℕ)}
    {I : Interpretation R (sig ℕ) D} (h : I.Orients J δ (ruleTL ss E) (ruleTR ss E)) :
    (∃ i j, matB I 0 i j ≠ 0) ∧ matB I 0 * matB I 0 = matB I 0 ∧
      (∀ s ∈ ss, matB I 0 * matU I (2 * s) * matB I 0 = matB I 0 * matU I (2 * s)) ∧
        ∀ e ∈ E, matB I 0 * sumW (fun s => matU I (2 * s)) e.1 = matB I 0 * sumW (fun s => matU I (2 * s)) e.2 := by
  have mem4 : ∀ e ∈ frameE, e ∈ outerE ss := fun e he => List.mem_append_right _ he
  have one : ∀ f : Frame ℕ, sumW (matF I) [[f]] = matF I f := fun f => by
    simp [sumW, matW]
  have nil : sumW (matF I) [[]] = 1 := by simp [sumW, matW]
  have hB0 : matB I 0 * matB I 0 = matB I 0 := by
    have h1 := outer_eq I h (mem4 ([[.bl]], [[]]) (by simp [frameE]))
    rwa [one, nil, mul_one] at h1
  have hB1 : matB I 0 * matB I 1 = matB I 0 := by
    have h1 := outer_eq I h (mem4 ([[.br]], [[]]) (by simp [frameE]))
    rwa [one, nil, mul_one] at h1
  have hA0 : matB I 0 * matA I 0 = matB I 0 := by
    have h1 := outer_eq I h (mem4 ([[.al]], [[]]) (by simp [frameE]))
    rwa [one, nil, mul_one] at h1
  have hA1 : matB I 0 * matA I 1 = matB I 0 := by
    have h1 := outer_eq I h (mem4 ([[.ar]], [[]]) (by simp [frameE]))
    rwa [one, nil, mul_one] at h1
  refine ⟨frontB_entry I hδ h, hB0, fun s hs => ?_, fun e he => ?_⟩
  · have h1 := outer_eq I h (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩) :
      shiftE s ∈ outerE ss)
    have e1 : sumW (matF I) (shiftE s).1 = matB I 0 * matU I (2 * s) := by
      simp [sumW, matW, shiftE, matF]
    have e2 : sumW (matF I) (shiftE s).2 = matU I (2 * s + 1) * matB I 0 := by
      simp [sumW, matW, shiftE, matF]
    rw [e1, e2, ← mul_assoc, hB0] at h1
    rw [h1, mul_assoc, mul_assoc, hB0]
  · have h1 := inner_eq I h hB1 hA0 hA1 (List.mem_map.2 ⟨e, he, rfl⟩ :
      mapE (fun s => Frame.u (2 * s)) e ∈ innerE E)
    rwa [show (mapE (fun s => Frame.u (2 * s)) e).1 = e.1.map (List.map fun s => Frame.u (2 * s))
      from rfl, show (mapE (fun s => Frame.u (2 * s)) e).2 =
        e.2.map (List.map fun s => Frame.u (2 * s)) from rfl, sumW_map, sumW_map] at h1

/-! ## The end of a run -/

section Run

variable {Q A : Type} {M : QueueMachine Q A} {nq : Q → ℕ} {nm : A → ℕ} {q₀ z₀ : Q}

/-- Each set of strict coordinates. A run that reaches the final state at step `T` gives a monotone
interpretation of dimension `T + 1` for each nonempty set `J` of strict coordinates, with matrix entries of at most two
and vector entries of at most one. -/
theorem orients_of_reaches_each {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CanonicallyOrderedAdd R] (hnq : Function.Injective nq) (hnm : Function.Injective nm) (Ql : List Q)
    (Al : List A) {w : List A} {T : ℕ} (hT : (M.run (q₀, w) T).1 = z₀) {J : Set (Fin (T + 1))} (hJ : J.Nonempty) :
    ∃ I : Interpretation R (sig ℕ) (T + 1), I.IsMonotone J ∧
      ((∀ s q i k, I.mat s q i k ≤ 2) ∧ ∀ s i, I.const s i ≤ 1) ∧
        I.Orients J 1 (ruleTL (runNames nq nm Ql Al) (runEqs M nq nm z₀ q₀ Ql Al (w.map nm)))
          (ruleTR (runNames nq nm Ql Al) (runEqs M nq nm z₀ q₀ Ql Al (w.map nm))) := by
  obtain ⟨j, hj⟩ := hJ
  obtain ⟨h1, h2⟩ := tau_orients_of_solution (R := R) hj 1 (runNames nq nm Ql Al)
    (solution_of_run hnq hnm hT Ql Al)
  refine ⟨_, h2 fun s i hi => ⟨i, hi, ?_⟩, solI_entries (fun s i k => ?_) 1 j, h1⟩
  · show 1 ≤ (1 : Matrix _ _ R) i i + _
    rw [Matrix.one_apply_eq]
    exact le_add_of_nonneg_right (zero_le _)
  · show (1 : Matrix _ _ R) i k + cellM M nq nm (q₀, w) T (s / 2) i k ≤ 2
    have h3 : (1 : Matrix (Fin (T + 1)) (Fin (T + 1)) R) i k ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs
      · exact le_rfl
      · exact zero_le _
    have h4 := add_le_add h3 (cellM_le_one (R := R) (M := M) (nq := nq) (nm := nm) (q₀, w) T (s / 2) i k)
    rwa [one_add_one_eq_two] at h4

/-- The first cell. The word between the start letter and the last letter leads the start cell to the cell of
the first step of the run. -/
theorem probe_first_cell (hnm : Function.Injective nm) (w : List A) (T : ℕ) :
    pathC (cmv M nq nm q₀ w T) ((w.map nm).map loadT ++ [3, 4]) (.lam 0) = some (.run 0) := by
  classical
  have h1 : ∀ (u u' : List A), w = u ++ u' →
      pathC (cmv M nq nm q₀ w T) (u'.map fun a => loadT (nm a)) (.lam u.length) = some (.lam w.length) := by
    intro u u'
    induction u' generalizing u with
    | nil =>
      intro h
      rw [h, List.append_nil]
      rfl
    | cons a u' ih =>
      intro h
      show (cmv M nq nm q₀ w T (loadT (nm a)) (.lam u.length)).bind
        (pathC _ (u'.map fun a => loadT (nm a))) = _
      have h2 : w[u.length]? = some a := by
        rw [h, List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      have h3 := ih (u ++ [a]) (by rw [h, List.append_assoc]; rfl)
      rw [List.length_append, List.length_singleton] at h3
      rw [tI_lam hnm, if_pos h2, Option.bind_some, h3]
  have h3 : pathC (cmv M nq nm q₀ w T) ((w.map nm).map loadT) (.lam 0) = some (.lam w.length) := by
    rw [List.map_map]
    exact h1 [] w rfl
  rw [pathC_append, h3, Option.bind_some]
  show (cmv M nq nm q₀ w T 3 (.lam w.length)).bind
    (fun d => (cmv M nq nm q₀ w T 4 d).bind some) = _
  rw [three_lam, Option.bind_some, opt_bind_self, four_row, if_pos rfl]

/-- The other final state. If the run does not visit the state `z₁`, then the test of `z₁` is undefined for
all cells. -/
theorem final_undefined (hnq : Function.Injective nq) {z₁ : Q} {w : List A} {T : ℕ}
    (h : ∀ i, (M.run (q₀, w) i).1 ≠ z₁) (c : Cell) : cmv M nq nm q₀ w T (stateT (nq z₁)) c = none := by
  classical
  cases c with
  | lam j => exact tS_lam _ _
  | row j i => exact tS_row _ _ _
  | run i => rw [tS_run hnq, if_neg (h i)]

end Run

/-! ## Polynomials with natural coefficients -/

section Coefficients

variable {μ : ℕ → ℕ} {A B : ℕ}

/-- The function of a letter in a solution, after a shift by one, is a polynomial with natural coefficients. -/
theorem exists_natural_monP (μ : ℕ → ℕ) (A B a : ℕ) : ∃ p : ℕ[X], p + 1 = monF μ A B a (X + C 1 : ℕ[X]) := by
  have h1 : 1 ≤ (monF μ A B a (X + C 1 : ℕ[X])).coeff 0 := by
    rw [coeff_zero_eq_eval_zero]
    have h2 : ((2 : ℕ[X])).eval 0 = 2 := by
      have : (2 : ℕ[X]) = C 2 := rfl
      rw [this, eval_C]
    unfold monF
    split_ifs
    · simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C, h2, zero_add, mul_one]
      exact Nat.one_le_two_pow
    · simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C, h2, zero_add, mul_one]
      exact Nat.one_le_two_pow
    · simp only [eval_add, eval_X, eval_C, eval_one]
      omega
    · simp only [eval_pow, eval_add, eval_X, eval_C, zero_add, one_pow]
      exact le_rfl
  refine ⟨(monF μ A B a (X + C 1 : ℕ[X])).erase 0 + C ((monF μ A B a (X + C 1 : ℕ[X])).coeff 0 - 1), ?_⟩
  generalize monF μ A B a (X + C 1 : ℕ[X]) = p at h1 ⊢
  have h3 : (C (p.coeff 0 - 1) : ℕ[X]) + 1 = C (p.coeff 0) := by
    rw [← C_1, ← C_add, Nat.sub_add_cancel h1]
  rw [add_assoc, h3, add_comm]
  exact monomial_add_erase p 0

theorem map_natural_monP {a : ℕ} {p : ℕ[X]} (h : p + 1 = monF μ A B a (X + C 1 : ℕ[X])) (K : Type*) [Field K] :
    p.map (Nat.castRingHom K) = monP μ A B a := by
  have h4 := congrArg (Polynomial.map (Nat.castRingHom K)) h
  rw [Polynomial.map_add, Polynomial.map_one] at h4
  have h5 : (monF μ A B a (X + C 1 : ℕ[X])).map (Nat.castRingHom K) = monF μ A B a (X + C 1 : K[X]) := by
    unfold monF
    have h6 : (2 : ℕ[X]).map (Nat.castRingHom K) = 2 := by
      have e : (2 : ℕ[X]) = 1 + 1 := by norm_num
      rw [e, Polynomial.map_add, Polynomial.map_one]
      norm_num
    split_ifs <;>
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_one, h6, map_one]
  rw [h5] at h4
  exact eq_sub_of_add_eq (h4.trans (by rfl))

variable {E : List Eqn}

/-- The polynomials of a solution orient both rules over each ordered field. -/
theorem field_of_natural {p : ℕ → ℕ[X]} (hp : ∀ a, p a + 1 = monF μ (tot μ (E ++ E)) 1 a (X + C 1 : ℕ[X]))
    (he : Pure (E ++ E)) (hμ : ∀ k, 1 ≤ μ k) (h0 : μ 0 = 1) (h1 : μ 1 = 1) (hs : SolvesE μ (E ++ E))
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (∀ a, KMono (1 : K) fun x => ((p a).map (Nat.castRingHom K)).eval x) ∧
      ∀ ρ ∈ tieRules E, ∀ x, 0 ≤ x → kval (fun a y => ((p a).map (Nat.castRingHom K)).eval y) ρ.2 x + 1 ≤
        kval (fun a y => ((p a).map (Nat.castRingHom K)).eval y) ρ.1 x := by
  have hq : ∀ a, (p a).map (Nat.castRingHom K) = monP μ (tot μ (E ++ E)) 1 a := fun a => map_natural_monP (hp a) K
  simp only [hq]
  refine ⟨fun a => ⟨fun t ht => ?_, fun t u ht htu => ?_⟩, fun ρ hρ t ht => ?_⟩
  · show 0 ≤ (monP μ (tot μ (E ++ E)) 1 a : K[X]).eval t
    rw [monP_eval]
    have := (monF_facts (R := K) (A := tot μ (E ++ E)) (B := 1) hμ a).1 (t + 1) (by linarith)
    linarith
  · show (monP μ (tot μ (E ++ E)) 1 a : K[X]).eval t + 1 ≤ (monP μ (tot μ (E ++ E)) 1 a : K[X]).eval u
    rw [monP_eval, monP_eval]
    have := (monF_facts (R := K) (A := tot μ (E ++ E)) (B := 1) hμ a).2 (t + 1) (u + 1) (by linarith) (by linarith)
    linarith
  · have e1 := monP_kval (μ := μ) (A := tot μ (E ++ E)) (B := 1) ρ.1 t
    have e2 := monP_kval (μ := μ) (A := tot μ (E ++ E)) (B := 1) ρ.2 t
    obtain ⟨s, h3⟩ := tie_model (R := K) he h0 h1 hs hρ
    obtain ⟨k1, k2⟩ := h3 (t + 1)
    have hD : 1 ≤ tot μ (E ++ E) * tot μ (E ++ E) := Nat.mul_pos (tot_pos hμ _) (tot_pos hμ _)
    let ν : ℕ → ℕ := fun _ => tot μ (E ++ E) * tot μ (E ++ E)
    have g1 := (monF_facts (R := K) (μ := ν) (A := s) (B := 1) (fun _ => hD) 5).2 (2 * (t + 1) + 3)
      (2 * (t + 1 + 3)) (by linarith) (by linarith)
    have g2 := (monF_facts (R := K) (μ := ν) (A := s) (B := 1) (fun _ => hD) 0).2 _ _
      (one_le_pow₀ (by linarith : (1 : K) ≤ 2 * (t + 1) + 3) : (1 : K) ≤ (2 * (t + 1) + 3) ^ (ν 5)) g1
    have g3 : 2 ^ s * (2 * (t + 1) + 3) ^ (tot μ (E ++ E) * tot μ (E ++ E)) + 1 ≤
      2 ^ s * (2 * (t + 1 + 3)) ^ (tot μ (E ++ E) * tot μ (E ++ E)) := g2
    linarith

/-- One family of polynomials. A solution of the equations in positive integers gives one family of
polynomials with natural coefficients that orients both rules over the natural numbers and over each ordered field. -/
theorem natural_polynomials (he0 : Pure E) (h : PosSolved E) : ∃ p : ℕ → ℕ[X],
    ((∀ a, StrictMono fun n => (p a).eval n) ∧
      ∀ ρ ∈ tieRules E, ∀ x, wval (fun a n => (p a).eval n) ρ.2 x < wval (fun a n => (p a).eval n) ρ.1 x) ∧
    ∀ (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      (∀ a, KMono (1 : K) fun x => ((p a).map (Nat.castRingHom K)).eval x) ∧
      ∀ ρ ∈ tieRules E, ∀ x, 0 ≤ x → kval (fun a y => ((p a).map (Nat.castRingHom K)).eval y) ρ.2 x + 1 ≤
        kval (fun a y => ((p a).map (Nat.castRingHom K)).eval y) ρ.1 x := by
  obtain ⟨m, hm, he⟩ := h
  obtain ⟨μ, hμ, h0, h1, hs⟩ := solves_norm (pure_append_self he0) hm (solvesE_append_self.mpr he)
  choose p hp using exists_natural_monP μ (tot μ (E ++ E)) 1
  -- the values at natural numbers are the same over the rational numbers
  have cast : ∀ (a n : ℕ), ((p a).map (Nat.castRingHom ℚ)).eval (n : ℚ) = (((p a).eval n : ℕ) : ℚ) := fun a n =>
    eval_natCast_map (Nat.castRingHom ℚ) (p a) n
  have castW : ∀ (w : List ℕ) (n : ℕ), kval (fun a y => ((p a).map (Nat.castRingHom ℚ)).eval y) w (n : ℚ) =
      ((wval (fun a n => (p a).eval n) w n : ℕ) : ℚ) := by
    intro w n
    induction w with
    | nil => rfl
    | cons a w ih =>
      show ((p a).map (Nat.castRingHom ℚ)).eval (kval _ w (n : ℚ)) = _
      rw [ih]
      exact cast a _
  obtain ⟨f1, f2⟩ := field_of_natural hp (pure_append_self he0) hμ h0 h1 hs ℚ
  refine ⟨p, ⟨fun a => strictMono_nat_of_lt_succ fun n => ?_, fun ρ hρ n => ?_⟩, fun K _ _ _ =>
    field_of_natural hp (pure_append_self he0) hμ h0 h1 hs K⟩
  · have h2 := (f1 a).2 (n : ℚ) ((n + 1 : ℕ) : ℚ) (Nat.cast_nonneg n) (by rw [Nat.cast_succ])
    dsimp only at h2
    rw [cast, cast, ← Nat.cast_succ, Nat.cast_le] at h2
    exact h2
  · have h2 := f2 ρ hρ (n : ℚ) (Nat.cast_nonneg n)
    rw [castW, castW, ← Nat.cast_succ, Nat.cast_le] at h2
    exact h2

end Coefficients

/-! ## Archimedean ordered fields -/

section ArchimedeanFields

universe u

/-- An Archimedean ordered field has a unique order embedding into the real numbers. The norm of the real numbers gives
a norm on the field, and the topology of this norm is the order topology. So each statement for all fields with a norm
and the order topology is a statement for all Archimedean ordered fields. -/
theorem of_normed {P : ∀ (K : Type u) [Field K] [LinearOrder K], Prop}
    (h : ∀ (K : Type u) [NormedField K] [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [Archimedean K], P K)
    (K : Type u) [i : Field K] [j : LinearOrder K] [s : IsStrictOrderedRing K] [a : Archimedean K] : P K := by
  let φ : K →+*o ℝ := LinearOrderedField.inducedOrderRingHom K ℝ
  have inj : Function.Injective (φ : K →+* ℝ) := (φ : K →+* ℝ).injective
  have mono : StrictMono φ := (OrderHomClass.mono φ).strictMono_of_injective inj
  letI n : NormedField K := NormedField.induced K ℝ (φ : K →+* ℝ) inj
  haveI o : OrderTopology K := induced_orderTopology φ mono.lt_iff_lt fun h => by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
    exact ⟨(q : K), by rwa [map_ratCast], by rwa [map_ratCast]⟩
  exact @h K n j s o a

/-- Two rules over a field. For each Archimedean ordered field the orientation of both rules, the removal of
one rule and the removal of a rule that decreases at every argument are equivalent to a solution of the equations in
positive integers. -/
theorem tieRules_archimedean_iff (E : List Eqn) (he : Pure E) (hp : HasSucc E)
    (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] :
    (SysKPoly K (tieRules E) ↔ PosSolved E) ∧ (KRemoves K (tieRules E) ↔ PosSolved E) ∧
      (KRemovesAll K (tieRules E) ↔ PosSolved E) :=
  of_normed (P := fun K _ _ => (SysKPoly K (tieRules E) ↔ PosSolved E) ∧ (KRemoves K (tieRules E) ↔ PosSolved E) ∧
      (KRemovesAll K (tieRules E) ↔ PosSolved E))
    (fun K _ _ _ _ _ => ⟨(tieRules_poly_iff K he hp).2.2.2.1, (tieRules_poly_iff K he hp).2.2.2.2,
      (general_removesAll_iff E he hp K).2.2⟩) K

/-- No algorithm for two rules over a field. The class lies between the orientation of both rules and the
removal of one rule, for polynomials over an Archimedean ordered field. -/
theorem not_computable_two_archimedean (matiyasevich : ¬ ComputablePred (SolvablePos ℕ))
    (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
    {X : List (List ℕ × List ℕ) → Prop} (h1 : ∀ ρ₁ ρ₂, SysKPoly K [ρ₁, ρ₂] → X [ρ₁, ρ₂])
    (h2 : ∀ ρ₁ ρ₂, X [ρ₁, ρ₂] → KRemoves K [ρ₁, ρ₂]) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ ρ₁ ρ₂, StrTerminates [ρ₁, ρ₂] → (f [ρ₁, ρ₂] = true ↔ X [ρ₁, ρ₂]) :=
  of_normed (P := fun K _ _ => (∀ ρ₁ ρ₂, SysKPoly K [ρ₁, ρ₂] → X [ρ₁, ρ₂]) →
      (∀ ρ₁ ρ₂, X [ρ₁, ρ₂] → KRemoves K [ρ₁, ρ₂]) →
      ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
        ∀ ρ₁ ρ₂, StrTerminates [ρ₁, ρ₂] → (f [ρ₁, ρ₂] = true ↔ X [ρ₁, ρ₂]))
    (fun K _ _ _ _ _ h3 h4 => not_computable_two_field (K := K) matiyasevich h3 h4) K h1 h2

end ArchimedeanFields

/-! ## Relative termination from a monotone interpretation -/

/-- Relative termination. A monotone matrix interpretation over the natural numbers that orients `rs` weakly
and `ρ` strictly proves that `ρ` terminates relative to `rs`. The entries have no bound. -/
theorem relTerminates_of_monotone {d : ℕ} {I : Interpretation ℕ strSig (d + 1)} (hm : I.IsMonotone {0})
    {rs : List (List ℕ × List ℕ)} {ρ : List ℕ × List ℕ} (hw : ∀ τ ∈ rs, I.Weak (strT τ.1) (strT τ.2))
    (ho : I.Orients {0} 1 (strT ρ.1) (strT ρ.2)) : RelTerminates rs ρ := by
  refine Subrelation.wf (r := InvImage (· < ·) fun w : List ℕ => I.eval 0 (strT w) 0) ?_
    (InvImage.wf _ wellFounded_lt)
  rintro v u ⟨u', v', h1, h2, h3⟩
  exact Nat.lt_of_succ_le (eval_rel_lt hm hw ho h1 h2 h3)

/-! ## One fixed system for all classes -/

/-- No computable function decides the property `X` on the rules with nonempty sides of the same length. -/
def NoRuleAlgorithm (X : List ℕ × List ℕ → Prop) : Prop :=
  ¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧
    ∀ ρ, ρ.1 ≠ [] → ρ.1.length = ρ.2.length → (f ρ = true ↔ X ρ)

/-- One fixed system for each property between the rules that finite systems of cells with ranks separate and the rules
without a conversion of the two sides. -/
theorem exists_core_system : ∃ rs : List (List ℕ × List ℕ),
    (∀ ρ ∈ rs, ρ.1 ≠ [] ∧ ρ.2 ≠ [] ∧ ρ.swap ∈ rs) ∧
      ∀ X : List ℕ × List ℕ → Prop,
        (∀ (S : CellSys) (ρ : List ℕ × List ℕ), S.Ranked → (∀ τ ∈ rs, S.Same τ.1 τ.2) → S.Sep ρ → X ρ) →
          (∀ ρ, X ρ → ¬ StrConv rs ρ.1 ρ.2) → NoRuleAlgorithm X := by
  obtain ⟨rs, pr, _, h1, h2, h3, _, h4⟩ := exists_ranked_system
  refine ⟨rs, fun ρ hρ => ⟨(h1 ρ hρ).1, (h1 ρ hρ).2.1, (h1 ρ hρ).2.2.1⟩, fun X hlow hup => ?_⟩
  have h5 : ∀ n, (pr n).1 ≠ [] ∧ (pr n).1.length = (pr n).2.length := fun n => by
    obtain ⟨u, _, hu⟩ := h3 n
    rw [hu]
    exact ⟨List.cons_ne_nil _ _, by simp⟩
  rintro ⟨f, hf, h⟩
  refine h4 ⟨fun n => !f (pr n), Primrec.not.to_comp.comp (hf.comp h2.to_comp), fun n => ⟨?_, fun h6 => ?_⟩⟩
  · rintro ⟨S, hS, hsame, hsep⟩
    have h6 : f (pr n) = true := (h _ (h5 n).1 (h5 n).2).2 (hlow S _ hS hsame hsep)
    show (!f (pr n)) = false
    rw [h6]
    rfl
  · have h7 : f (pr n) = false := Bool.eq_false_iff.2 fun h7 => hup _ ((h _ (h5 n).1 (h5 n).2).1 h7) h6
    show (!f (pr n)) = true
    rw [h7]
    rfl

/-- One system for all classes. For one fixed finite system `rs`, closed under the exchange of the sides and
with nonempty sides, none of the following properties of a rule `ρ` has an algorithm on the rules with nonempty sides of
the same length.
* A property that holds if a monotone interpretation over the natural numbers with triangular matrices and the entries
zero and one removes `ρ`, and that implies a removal by a matrix interpretation over an ordered semiring of some
dimension, for some strict coordinates and some positive step.
* The rule `ρ` terminates relative to `rs`.
* The number of uses of `ρ` is at most the length of the first word.
* An arctic interpretation of a class `P` removes `ρ`. The class contains all small interpretations of one of the two
kinds, and all its interpretations are somewhere finite.
* The same with values in place of entries, for interpretations that keep the vectors with a first coordinate of at
least zero. -/
theorem exists_system_all : ∃ rs : List (List ℕ × List ℕ),
    (∀ ρ ∈ rs, ρ.1 ≠ [] ∧ ρ.2 ≠ [] ∧ ρ.swap ∈ rs) ∧
    (∀ (R : Type*) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] (X : List ℕ × List ℕ → Prop),
      (∀ ρ, TriRemoval rs ρ → X ρ) →
      (∀ ρ, X ρ → ∃ (D : ℕ) (J : Set (Fin D)) (δ : R), 0 < δ ∧ ∃ I : Interpretation R strSig D,
        (∀ τ ∈ rs, I.Weak (strT τ.1) (strT τ.2)) ∧ I.Orients J δ (strT ρ.1) (strT ρ.2)) → NoRuleAlgorithm X) ∧
    NoRuleAlgorithm (RelTerminates rs) ∧ NoRuleAlgorithm (RelLinear rs) ∧
    (∀ (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (γ : Γ), 0 < γ →
      ∀ P : ∀ D : ℕ, ArcticInterpretation Γ (D + 1) → Prop,
        ((∀ D I, I.Small γ → P D I) ∨ ∀ D I, I.SmallPos γ → (∀ a, I.mat a 0 0 = 0) → P D I) →
          ((∀ D I, P D I → I.SomewhereFinite) →
            NoRuleAlgorithm fun ρ => ∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)), P D I ∧
              (∀ τ ∈ rs, I.Weak τ.1 τ.2) ∧ I.Strict ρ.1 ρ.2) ∧
          ((∀ D I, P D I → KeepsFirst I) →
            NoRuleAlgorithm fun ρ => ∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)), P D I ∧
              (∀ τ ∈ rs, I.WeakVal τ.1 τ.2) ∧ I.StrictVal ρ.1 ρ.2)) := by
  obtain ⟨rs, h1, h2⟩ := exists_core_system
  have hs : ∀ τ ∈ rs, τ.swap ∈ rs := fun τ hτ => (h1 τ hτ).2.2
  refine ⟨rs, h1, fun R _ _ _ X hlow hup => h2 X (fun S ρ hS hsame hsep => ?_) fun ρ hX hc => ?_,
    h2 _ (fun S ρ hS hsame hsep => ?_) fun ρ h hc => not_relTerminates_of_conv hs hc h,
    h2 _ (fun S ρ hS hsame hsep => (triRemoval_of_cells hS hsame hsep).2) fun ρ h hc =>
      not_relTerminates_of_conv hs hc h.relTerminates,
    fun Γ _ _ _ γ hγ P hP => ⟨fun hfin => h2 _ (fun S ρ _ hsame hsep => ?_) fun ρ hX hc => ?_,
      fun hkeep => h2 _ (fun S ρ _ hsame hsep => ?_) fun ρ hX hc => ?_⟩⟩
  · exact hlow ρ (triRemoval_of_cells hS hsame hsep).1
  · obtain ⟨D, J, δ, hδ, I, hw, ho⟩ := hup ρ hX
    exact not_orients_of_conv hδ hs hw hc ho
  · exact (triRemoval_of_cells hS hsame hsep).1.unitRemoval.relTerminates
  · obtain ⟨D, I, a1, a2, a3⟩ := arctic_of_cells S hsame hsep hγ
    obtain ⟨u, _, hu, _⟩ := hsep
    rcases hP with hP | hP
    · exact ⟨D, I, hP D I a1, a2, a3⟩
    · obtain ⟨b1, b2, b3⟩ := smallPos_of_small (fun τ hτ => ⟨(h1 τ hτ).1, (h1 τ hτ).2.1⟩)
        (by rw [hu]; exact List.cons_ne_nil _ _) (by rw [hu]; exact List.cons_ne_nil _ _) a1 a2 a3
      exact ⟨D, firstCol I, hP D _ b1 a1.2.1, b2, b3⟩
  · obtain ⟨D, I, hI, hw, hst⟩ := hX
    obtain ⟨e1, e2⟩ := arctic_conv hs hw hc
    refine Strict.not_weak (hfin D I hI) hst ⟨fun i j => ?_, fun i => ?_⟩
    · rw [e1]
    · rw [e2]
  · obtain ⟨D, I, a1, a2, a3⟩ := arctic_of_cells S hsame hsep hγ
    obtain ⟨u, _, hu, _⟩ := hsep
    rcases hP with hP | hP
    · exact ⟨D, I, hP D I a1, fun τ hτ => Weak.weakVal I (a2 τ hτ), Strict.strictVal I a3⟩
    · obtain ⟨b1, b2, b3⟩ := smallPos_of_small (fun τ hτ => ⟨(h1 τ hτ).1, (h1 τ hτ).2.1⟩)
        (by rw [hu]; exact List.cons_ne_nil _ _) (by rw [hu]; exact List.cons_ne_nil _ _) a1 a2 a3
      exact ⟨D, firstCol I, hP D _ b1 a1.2.1, fun τ hτ => Weak.weakVal _ (b2 τ hτ), Strict.strictVal _ b3⟩
  · obtain ⟨D, I, hI, hw, hst⟩ := hX
    have hfin : I.SomewhereFinite := fun a => (hkeep D I hI a).imp
      (fun h => ne_bot_of_le_ne_bot (WithBot.coe_ne_bot (a := (0 : Γ))) h)
      fun h => ne_bot_of_le_ne_bot (WithBot.coe_ne_bot (a := (0 : Γ))) h
    obtain ⟨x, hx, i, hi⟩ := StrictVal.exists_lt hfin hst
    rw [arctic_conv_val (hkeep D I hI) hs hw hc hx] at hi
    exact lt_irrefl _ hi

/-- One system and seven problems. For one fixed finite system `rs` with nonempty sides none of the following
problems has an algorithm on the rules `ρ` with nonempty sides of the same length: a monotone interpretation over the
natural numbers of some dimension removes `ρ`, the same with triangular matrices, `ρ` terminates relative to `rs`, the
number of uses of `ρ` is at most the length of the first word, an arctic interpretation of the first or of the second
class of the literature removes `ρ`, and an arctic interpretation that keeps the strict order removes `ρ`. -/
theorem exists_system_seven : ∃ rs : List (List ℕ × List ℕ),
    (∀ ρ ∈ rs, ρ.1 ≠ [] ∧ ρ.2 ≠ [] ∧ ρ.swap ∈ rs) ∧
    (NoRuleAlgorithm fun ρ => ∃ (D : ℕ) (I : Interpretation ℕ strSig (D + 1)), I.IsMonotone {0} ∧
      (∀ τ ∈ rs, I.Weak (strT τ.1) (strT τ.2)) ∧ I.Orients {0} 1 (strT ρ.1) (strT ρ.2)) ∧
    (NoRuleAlgorithm fun ρ => ∃ (D : ℕ) (I : Interpretation ℕ strSig (D + 1)), I.IsMonotone {0} ∧ I.IsTriangular ∧
      (∀ τ ∈ rs, I.Weak (strT τ.1) (strT τ.2)) ∧ I.Orients {0} 1 (strT ρ.1) (strT ρ.2)) ∧
    NoRuleAlgorithm (RelTerminates rs) ∧ NoRuleAlgorithm (RelLinear rs) ∧
    (NoRuleAlgorithm fun ρ => ∃ (D : ℕ) (I : ArcticInterpretation ℤ (D + 1)),
      ((∀ a i j, I.mat a i j = ⊥ ∨ 0 ≤ I.mat a i j) ∧ (∀ a i, I.const a i = ⊥ ∨ 0 ≤ I.const a i) ∧
        I.SomewhereFinite) ∧ (∀ τ ∈ rs, I.Weak τ.1 τ.2) ∧ I.Strict ρ.1 ρ.2) ∧
    (NoRuleAlgorithm fun ρ => ∃ (D : ℕ) (I : ArcticInterpretation ℤ (D + 1)),
      (∀ a, 0 ≤ I.const a 0) ∧ (∀ τ ∈ rs, I.Weak τ.1 τ.2) ∧ I.Strict ρ.1 ρ.2) ∧
    NoRuleAlgorithm fun ρ => ∃ (D : ℕ) (I : ArcticInterpretation ℤ (D + 1)),
      KeepsStrict I ∧ (∀ τ ∈ rs, I.Weak τ.1 τ.2) ∧ I.Strict ρ.1 ρ.2 := by
  obtain ⟨rs, h1, h2, h3, h4, h5⟩ := exists_system_all
  refine ⟨rs, h1, h2 ℕ _ (fun ρ h => ?_) fun ρ h => ?_, h2 ℕ _ (fun ρ h => ?_) fun ρ h => ?_, h3, h4,
    (h5 ℤ 1 one_pos (fun _ I => (∀ a i j, I.mat a i j = ⊥ ∨ 0 ≤ I.mat a i j) ∧
      (∀ a i, I.const a i = ⊥ ∨ 0 ≤ I.const a i) ∧ I.SomewhereFinite) (Or.inl fun D I hs => ?_)).1
        fun D I h => h.2.2,
    (h5 ℤ 1 one_pos (fun _ I => ∀ a, 0 ≤ I.const a 0) (Or.inr fun _ _ hs _ a => (hs.2.2 a).ge)).1 fun _ _ h a =>
      Or.inr (ne_bot_of_le_ne_bot (WithBot.coe_ne_bot (a := (0 : ℤ))) (h a)),
    (h5 ℤ 1 one_pos (fun _ I => KeepsStrict I) (Or.inl fun _ _ h => keepsStrict_of_small h)).1 fun _ _ h a =>
      (h.1 a).imp (fun h => ne_bot_of_le_ne_bot (WithBot.coe_ne_bot (a := (0 : ℤ))) h)
        fun h => ne_bot_of_le_ne_bot (WithBot.coe_ne_bot (a := (0 : ℤ))) h⟩
  · obtain ⟨D, I, a1, _, _, a2, a3⟩ := h
    exact ⟨D, I, a1, a2, a3⟩
  · obtain ⟨D, I, _, a2, a3⟩ := h
    exact ⟨D + 1, {0}, 1, one_pos, I, a2, a3⟩
  · obtain ⟨D, I, a1, a4, _, a2, a3⟩ := h
    exact ⟨D, I, a1, a4, a2, a3⟩
  · obtain ⟨D, I, _, _, a2, a3⟩ := h
    exact ⟨D + 1, {0}, 1, one_pos, I, a2, a3⟩
  · refine ⟨fun a i j => ?_, fun a i => Or.inl (hs.2.2 a i), fun a => Or.inl ?_⟩
    · rcases hs.1 a i j with h | h | h
      · exact Or.inl h
      · exact Or.inr h.ge
      · refine Or.inr ?_
        rw [h, ← WithBot.coe_zero, WithBot.coe_le_coe]
        exact zero_le_one
    · rw [hs.2.1 a]
      exact WithBot.coe_ne_bot (a := (0 : ℤ))

/-! ## One fixed alphabet for the systems that terminate -/

/-- One alphabet. There are one fixed system `R₀`, one letter `B` and one finite list `Δ` of letters with the
following property. The input is a rule `ρ`, two rules of the system depend on it, and all letters of the system are in
`Δ`. Let `X` hold for each system with a monotone matrix interpretation over the natural numbers, and let `X` exclude the
growth of `Explodes`. No computable function gives the right answer for `X` on all inputs with a terminating system. -/
theorem exists_string_family_alphabet : ∃ (R₀ : List (List ℕ × List ℕ)) (B : ℕ) (Δ : List ℕ),
    ∀ X : List (List ℕ × List ℕ) → Prop, (∀ rs, MonoOriented rs → X rs) → (∀ rs, X rs → ¬ Explodes rs) →
      ¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧
        ∀ ρ, (∀ τ ∈ withRule R₀ B ρ, ∀ x ∈ τ.1 ++ τ.2, x ∈ Δ) → StrTerminates (withRule R₀ B ρ) →
          (f ρ = true ↔ X (withRule R₀ B ρ)) := by
  obtain ⟨rs, pr, Γ, h1, h2, _, ⟨h3, h4⟩, h5⟩ := exists_separating_system
  obtain ⟨B, hB⟩ := exists_letter_bound Γ
  refine ⟨fuelBase rs Γ B, B, Γ ++ [B, B + 1, B + 2, B + 3], fun X hlow hup => ?_⟩
  rintro ⟨f, hf, h⟩
  have hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x < B := fun τ hτ x hx => hB x (h3 τ hτ x hx)
  have hpr : ∀ n, ∀ x ∈ (pr n).1 ++ (pr n).2, x < B := fun n x hx => hB x (h4 n x hx)
  have ht : ∀ n, StrTerminates (withRule (fuelBase rs Γ B) B (pr n)) := fun n =>
    fuelSys_terminates hrs hB (hpr n)
  have hl : ∀ n, ∀ τ ∈ withRule (fuelBase rs Γ B) B (pr n), ∀ x ∈ τ.1 ++ τ.2, x ∈ Γ ++ [B, B + 1, B + 2, B + 3] := by
    intro n τ hτ x hx
    have a1 : ∀ x ∈ (pr n).1, x ∈ Γ := fun x hx => h4 n x (List.mem_append_left _ hx)
    have a2 : ∀ x ∈ (pr n).2, x ∈ Γ := fun x hx => h4 n x (List.mem_append_right _ hx)
    rw [List.mem_append]
    cases (mem_fuelSys (rs := rs) (Γ := Γ) (B := B) (ρ := pr n)).1 hτ with
    | loop =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with (hx | hx) | hx | hx
      · omega
      · exact Or.inl (a1 x hx)
      · exact Or.inl (a2 x hx)
      · omega
    | burn =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (a1 x hx)
      · omega
      · exact Or.inl (a1 x hx)
    | use hσ =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (h3 _ hσ x (List.mem_append_left _ hx))
      · omega
      · exact Or.inl (h3 _ hσ x (List.mem_append_right _ hx))
    | move hy =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with (rfl | hx) | hx | rfl
      · exact Or.inl hy
      · omega
      · omega
      · exact Or.inl hy
    | double =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      omega
    | copy =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      omega
    | drop =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      omega
  refine h5 ⟨fun n => !f (pr n), Primrec.not.to_comp.comp (hf.comp h2.to_comp), fun n => ⟨?_, fun hc => ?_⟩⟩
  · rintro ⟨S, hS, hsep⟩
    have h6 : f (pr n) = true :=
      (h _ (hl n) (ht n)).2 (hlow _ (fuel_orients_of_cells hS hsep hrs hB (hpr n)))
    show (!f (pr n)) = false
    rw [h6]
    rfl
  · have h6 : f (pr n) = false := Bool.eq_false_iff.2 fun h6 =>
      hup _ ((h _ (hl n) (ht n)).1 h6) (explodes_of_conv B (fun τ hτ => (h1 τ hτ).2.2) h3 (h4 n) hc)
    show (!f (pr n)) = true
    rw [h6]
    rfl

end ObservationBoundary.Meta.MatrixTermination
