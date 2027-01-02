/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.TieNaturalPolynomials
import ObservationBoundary.Meta.MatrixTermination.TwoExponentialRules

set_option autoImplicit false

/-!
# Two string rules for an arbitrary list of equations

The modules on two rules use lists of equations that start with an equation `z = 1 + z′` between two new unknowns. This
module proves the equivalences for each list of equations `u₁ ⋯ u_k = w₁ ⋯ w_l` and `u₁ ⋯ u_k = 1 + w₁ ⋯ w_l` with at
least one equation of the second form. It also treats the removal of a rule that decreases at every argument, the
relations between two functions under a limit in place of a lower bound, and polynomials that are compared for large
arguments only.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Polynomial Filter

/-! ## The removal of a rule that decreases at every argument -/

section Removal

/-- No computable function gives the right answer for `P` on all pairs of rules that terminate together. -/
def NoPairAlgorithm (P : List (List ℕ × List ℕ) → Prop) : Prop := ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
    ∀ a b : List ℕ × List ℕ, StrTerminates [a, b] → (f [a, b] = true ↔ P [a, b])

/-- Linear functions over the natural numbers with positive slopes raise the value for no rule, and one rule
decreases at every argument. -/
def LinRemovesAll (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ m c : ℕ → ℕ, (∀ a, 1 ≤ m a) ∧ (∀ ρ ∈ rs, ∀ x, linVal m c ρ.2 x ≤ linVal m c ρ.1 x) ∧
    ∃ ρ ∈ rs, ∀ x, linVal m c ρ.2 x < linVal m c ρ.1 x

/-- Polynomial interpretations over the natural numbers raise the value for no rule, and one rule decreases at every
argument. -/
def PolyRemovesAll (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ f : ℕ → ℕ → ℕ, (∀ a, StrictMono (f a) ∧ IsPoly (f a)) ∧ (∀ ρ ∈ rs, ∀ x, wval f ρ.2 x ≤ wval f ρ.1 x) ∧
    ∃ ρ ∈ rs, ∀ x, wval f ρ.2 x < wval f ρ.1 x

/-- Polynomials over the ordered field raise the value for no rule, and one rule decreases by the common step at
every argument. -/
def KRemovesAll (K : Type*) [Field K] [LinearOrder K] (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ δ : K, 0 < δ ∧ ∃ p : ℕ → K[X], (∀ a, KMono δ fun x => (p a).eval x) ∧
    (∀ ρ ∈ rs, ∀ x, 0 ≤ x → kval (fun a y => (p a).eval y) ρ.2 x ≤ kval (fun a y => (p a).eval y) ρ.1 x) ∧
    ∃ ρ ∈ rs, ∀ x, 0 ≤ x → kval (fun a y => (p a).eval y) ρ.2 x + δ ≤ kval (fun a y => (p a).eval y) ρ.1 x

variable {rs : List (List ℕ × List ℕ)}

theorem linRemovesAll_between (ne : rs ≠ []) :
    (LinOriented rs → LinRemovesAll rs) ∧ (LinRemovesAll rs → LinRemoves rs) := by
  constructor
  · rintro ⟨m, c, hm, h⟩
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil rs ne
    exact ⟨m, c, hm, fun t ht n => (h t ht n).le, r, hr, h r hr⟩
  · rintro ⟨m, c, hm, hw, r, hr, h⟩
    exact ⟨m, c, hm, hw, r, hr, 0, h 0⟩

theorem polyRemovesAll_between (ne : rs ≠ []) :
    (PolyOriented rs → PolyRemovesAll rs) ∧ (PolyRemovesAll rs → PolyRemoves rs) := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil rs ne
    exact ⟨f, hf, fun t ht n => (h t ht n).le, r, hr, h r hr⟩
  · rintro ⟨f, hf, hw, r, hr, h⟩
    exact ⟨f, hf, hw, r, hr, 0, h 0⟩

theorem kRemovesAll_between (K : Type*) [NormedField K] [LinearOrder K] [IsStrictOrderedRing K] (ne : rs ≠ []) :
    (SysKPoly K rs → KRemovesAll K rs) ∧ (KRemovesAll K rs → KRemoves K rs) := by
  constructor
  · rintro ⟨δ, hδ, p, hp, h⟩
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil rs ne
    refine ⟨δ, hδ, p, hp, fun t ht n hn => ?_, r, hr, h r hr⟩
    have := h t ht n hn
    linarith
  · rintro ⟨δ, hδ, p, hp, hw, r, hr, h⟩
    refine ⟨δ, hδ, p, hp, hw, r, hr, 0, le_rfl, ?_⟩
    have := h 0 le_rfl
    linarith

/-- The removed rule decreases at every argument. No algorithm decides
the removal for linear functions and for polynomials over the natural numbers, and for polynomials over the
rational and over the real numbers. -/
theorem not_computable_two_removals (h : ¬ ComputablePred (SolvablePos ℕ)) :
    NoPairAlgorithm LinRemovesAll ∧ NoPairAlgorithm PolyRemovesAll ∧
      NoPairAlgorithm (KRemovesAll ℚ) ∧ NoPairAlgorithm (KRemovesAll ℝ) := by
  have pair : ∀ a b : List ℕ × List ℕ, [a, b] ≠ [] := fun _ _ => List.cons_ne_nil _ _
  exact ⟨not_computable_two_rules h (fun a b => (linRemovesAll_between (pair a b)).1)
      (fun a b h' => linRemoves_poly ((linRemovesAll_between (pair a b)).2 h')),
    not_computable_two_rules h (fun a b h' => (polyRemovesAll_between (pair a b)).1 (polyOriented_of_nat (natPoly_of_linear h')))
      (fun a b => (polyRemovesAll_between (pair a b)).2),
    not_computable_two_field (K := ℚ) h (fun a b => (kRemovesAll_between ℚ (pair a b)).1)
      (fun a b => (kRemovesAll_between ℚ (pair a b)).2),
    not_computable_two_field (K := ℝ) h (fun a b => (kRemovesAll_between ℝ (pair a b)).1)
      (fun a b => (kRemovesAll_between ℝ (pair a b)).2)⟩

end Removal

/-! ## An arbitrary list of equations -/

section General

set_option maxHeartbeats 700000

/-- The second pair of rules for a list of equations. The list is doubled as in the paper. -/
def tieRules (E : List Eqn) : List (List ℕ × List ℕ) := [tie1 (E ++ E), tie2 (E ++ E)]

/-- The first pair of rules for a list of equations. -/
def squareRules (E : List Eqn) : List (List ℕ × List ℕ) := [rule1 E, rule2 E]

/-- The equations have a solution in positive integers. -/
def PosSolved (E : List Eqn) : Prop := ∃ m : ℕ → ℕ, (∀ i, 1 ≤ m i) ∧ SolvesE m E

/-- One of the equations has the form `u = 1 + w`. -/
def HasSucc (E : List Eqn) : Prop := ∃ e ∈ E, e.1 = true

/-- Each letter of the two rules has a polynomial for large arguments. -/
def PolOn (E : List Eqn) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ ρ ∈ tieRules E, ∀ z ∈ ρ.1 ++ ρ.2, Pol (f z)

variable {E : List Eqn}

theorem pure_append_self (h : Pure E) : Pure (E ++ E) := fun _ he =>
  h _ ((List.mem_append.mp he).elim id id)

theorem hasSucc_append_self (h : HasSucc E) : ∃ e ∈ E ++ E, e.1 = true := by
  obtain ⟨e, he, hs⟩ := h
  exact ⟨e, List.mem_append_left _ he, hs⟩

theorem solvesE_append_self {m : ℕ → ℕ} : SolvesE m (E ++ E) ↔ SolvesE m E :=
  ⟨fun h _ he => h _ (List.mem_append_left _ he),
   fun h _ he => h _ ((List.mem_append.mp he).elim id id)⟩

/-- For each list of equations with an equation `u = 1 + w` the orientation of both
rules and the removal of one rule by linear functions are equivalent to a solution in positive integers. -/
theorem squareRules_iff (he : Pure E) (hp : HasSucc E) :
    (LinOriented (squareRules E) ↔ PosSolved E) ∧ (LinRemoves (squareRules E) ↔ PosSolved E) := by
  have a : LinOriented (squareRules E) → LinRemoves (squareRules E) := linRemoves_of_lin (List.cons_ne_nil _ _)
  have b : LinRemoves (squareRules E) → PosSolved E := solves_of_lin he hp
  have c : PosSolved E → LinOriented (squareRules E) := by
    rintro ⟨m, hm, hs⟩
    obtain ⟨e, he', _⟩ := hp
    exact lin_of_solves he (List.ne_nil_of_mem he') hm hs
  exact ⟨⟨fun h => b (a h), c⟩, ⟨b, fun h => a (c h)⟩⟩

/-- If the first equation is `z = 1 + t` with two different unknowns, both pairs of rules
terminate. -/
theorem general_terminates {z t : ℕ} {L : List Eqn} (h : E = (true, [z], [t]) :: L) (hne : z ≠ t)
    (he : Pure E) : StrTerminates (squareRules E) ∧ StrTerminates (tieRules E) := by
  subst E
  constructor
  · obtain ⟨N, k, ok⟩ := weight_drop (z := z) (s := t) he rfl rfl hne
    refine Subrelation.wf (r := InvImage (· < ·) (potT N k z t [])) ?_ (InvImage.wf _ wellFounded_lt)
    rintro v u ⟨x, y, ρ, hρ, rfl, rfl⟩
    exact ok ρ hρ x y
  · obtain ⟨M, ok⟩ := tie_drop (z := z) (s := t) (pure_append_self he) rfl rfl (Ne.symm hne)
    refine Subrelation.wf (r := InvImage (· < ·) (potN M z t [] 0 0)) ?_ (InvImage.wf _ wellFounded_lt)
    rintro v u ⟨x, y, ρ, hρ, rfl, rfl⟩
    exact ok ρ hρ x y

theorem natPoly_of_posSolved (hE0 : Pure E) (h : PosSolved E) : NatPolyOriented (tieRules E) := by
  obtain ⟨m, hm, he⟩ := h
  obtain ⟨μ, hμ, h0, h1, hs⟩ := solves_norm (pure_append_self hE0) hm (solvesE_append_self.mpr he)
  refine ⟨fun a => monF μ (tot μ (E ++ E)) 1 a X, fun a => ?_, fun ρ hρ n => ?_⟩
  · have h2 : (fun n => (monF μ (tot μ (E ++ E)) 1 a (X : ℕ[X])).eval n) = fun n : ℕ => monF μ (tot μ (E ++ E)) 1 a n :=
      funext fun n => monN_eval _ _ _ _
    show StrictMono fun n => (monF μ (tot μ (E ++ E)) 1 a (X : ℕ[X])).eval n
    rw [h2]
    exact monF_strictMono hμ _ _ _
  · obtain ⟨s, h3⟩ := tie_model (R := ℕ) (pure_append_self hE0) h0 h1 hs hρ
    obtain ⟨k1, k2⟩ := h3 n
    have hD : 1 ≤ tot μ (E ++ E) * tot μ (E ++ E) := Nat.mul_pos (tot_pos hμ _) (tot_pos hμ _)
    show wval (fun a n => (monF μ (tot μ (E ++ E)) 1 a (X : ℕ[X])).eval n) ρ.2 n <
      wval (fun a n => (monF μ (tot μ (E ++ E)) 1 a (X : ℕ[X])).eval n) ρ.1 n
    rw [monN_wval, monN_wval, k1, k2]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (Nat.one_le_iff_ne_zero.1 hD))
      (Nat.pow_pos two_pos)

/-- The lower and upper tower bounds are at the same finite height. Each letter
either agrees eventually with a natural polynomial or satisfies both fast growth bounds. -/
def GrowthProfile (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ a, StrictMono (f a) ∧ (Pol (f a) ∨ Fast (f a)) ∧ ∃ k, Hgt k (f a)

/-- Strict increase and eventual agreement with the exponential grammar suffice. -/
theorem growth_of_eventual {f : ℕ → ℕ → ℕ}
    (hf : ∀ a, StrictMono (f a) ∧ ∃ g, IsExp g ∧ ∀ᶠ n in atTop, g n = f a n) :
    GrowthProfile f := by
  intro a
  obtain ⟨g, hg, hfg⟩ := (hf a).2
  refine ⟨(hf a).1, (pol_or_fast hg).imp (fun h => h.congr hfg) (fun h => h.congr hfg), ?_⟩
  rcases height_of_isExp hg with ⟨c, N, hN⟩ | ⟨k, hk⟩
  · obtain ⟨M, hM⟩ := eventually_atTop.1 hfg
    have h1 := (hf a).1 (Nat.lt_succ_self (max N M))
    rw [← hM _ (le_max_right N M), ← hM _ ((le_max_right N M).trans (Nat.le_succ _)),
      hN _ (le_max_left N M), hN _ ((le_max_left N M).trans (Nat.le_succ _))] at h1
    exact absurd h1 (lt_irrefl _)
  · exact ⟨k, hk.congr hfg⟩

/-- The weak comparisons can hold on different unbounded sets. At each new bound
the strict comparison can use either rule and a fresh input. -/
def CofinalComparisons (f : ℕ → ℕ → ℕ) (rs : List (List ℕ × List ℕ)) : Prop :=
  (∀ ρ ∈ rs, ∀ B, ∃ n ≥ B, wval f ρ.2 n ≤ wval f ρ.1 n) ∧
  (∀ B, ∃ ρ ∈ rs, ∃ n ≥ B, wval f ρ.2 n < wval f ρ.1 n)

/-- Recovery of a solution from cofinal comparisons uses no common checking schedule. -/
theorem posSolved_of_cofinal (hE0 : Pure E) (hp0 : HasSucc E) {f : ℕ → ℕ → ℕ}
    (hf : GrowthProfile f) (comp : CofinalComparisons f (tieRules E)) :
    PolOn E f ∧ PosSolved E := by
  have hE := pure_append_self hE0
  have hm : ∀ a, StrictMono (f a) := fun a => (hf a).1
  have hF : ∀ a, StrictMono (f a) ∧ (Pol (f a) ∨ Fast (f a)) := fun a => ⟨(hf a).1, (hf a).2.1⟩
  have hH : ∀ a, ∃ k, Hgt k (f a) := fun a => (hf a).2.2
  obtain ⟨hw, hs⟩ := comp
  obtain ⟨σ, hσ, x₀, _, hlt⟩ := hs 0
  have w1 : ∀ B, ∃ x ≥ B, wval f (tie1 (E ++ E)).2 x ≤ wval f (tie1 (E ++ E)).1 x := hw _ List.mem_cons_self
  have w2 : ∀ B, ∃ x ≥ B, wval f (tie2 (E ++ E)).2 x ≤ wval f (tie2 (E ++ E)).1 x :=
    hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
  choose k hk using hH
  obtain ⟨k0, k1⟩ := heights_zero_cofinal hE (hasSucc_append_self hp0) hk hw
  have p0 : Pol (f 0) := (hk 0).2.2 k0
  have p1 : Pol (f 1) := (hk 1).2.2 k1
  obtain ⟨u1, u2⟩ := unk_ties hE
  have ne1 : ∃ x, f 1 x ≠ x := by
    by_contra hid
    have h1 : ∀ x, f 1 x = x := fun x => by
      by_contra h
      exact hid ⟨x, h⟩
    have h0 := zero_id_cofinal hE hm h1 w2
    have same := wval_unk hm h0 h1
    rcases List.mem_cons.1 hσ with rfl | hσ
    · have h3 := hlt
      rw [same (tie1 _).2, same (tie1 _).1, u1] at h3
      exact lt_irrefl _ h3
    · rw [List.mem_singleton.1 hσ] at hlt
      have h3 := hlt
      rw [same (tie2 _).2, same (tie2 _).1, u2] at h3
      exact lt_irrefl _ h3
  obtain ⟨L, hLd⟩ : ∃ L, L = (tie1 (E ++ E)).1 ++ ((tie1 (E ++ E)).2 ++ ((tie2 (E ++ E)).1 ++ (tie2 (E ++ E)).2)) :=
    ⟨_, rfl⟩
  have hL : ∀ z ∈ L, Pol (f z) := fun z hz => by
    rw [hLd] at hz
    have c4 : ([1, 4, 4, 4] : List ℕ).count 4 = 3 := rfl
    rcases rule_letter hz with h | h | h
    · match z, h with
      | 0, _ => exact p0
      | 1, _ => exact p1
    · refine (hF z).2.resolve_right (not_fast_cofinal hE hF p0 p1 ne1 w1 ?_)
      rw [h, List.count_append, c4]
      exact Nat.le_add_left _ _
    · refine (hF z).2.resolve_right (not_fast_cofinal hE hF p0 p1 ne1 w1 ?_)
      have h2 : z ∈ E.flatMap (pathP []) := by
        rw [List.flatMap_append] at h
        exact (List.mem_append.1 h).elim id id
      have h3 := List.count_pos_iff.2 h2
      rw [count_even] at h3
      rw [List.count_append, List.flatMap_append, List.count_append, count_even]
      omega
  have hq : ∀ a, ∃ q : ℕ[X], 0 < q.natDegree ∧ (Pol (f a) → ∃ N, ∀ n, N ≤ n → f a n = q.eval n) := fun a => by
    by_cases h : Pol (f a)
    · obtain ⟨q, N, hN⟩ := h
      refine ⟨q, ?_, fun _ => ⟨N, hN⟩⟩
      by_contra h0
      have h1 : ∀ n, q.eval n = q.coeff 0 := fun n => by
        rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0), eval_C, coeff_C_zero]
      have h2 := hm a (Nat.lt_succ_self N)
      rw [hN N le_rfl, hN (N + 1) (Nat.le_succ N), h1, h1] at h2
      exact lt_irrefl _ h2
    · exact ⟨X, by rw [natDegree_X]; exact one_pos, fun h1 => absurd h1 h⟩
  choose q hq0 hq1 using hq
  obtain ⟨N, hN⟩ := common_bound (P := fun z n => f z n = (q z).eval n) L fun z hz => hq1 z (hL z hz)
  have val : ∀ w : List ℕ, (∀ z ∈ w, z ∈ L) → ∀ n, N ≤ n →
      kval (fun a y => ((q a).map (Nat.castRingHom ℝ)).eval y) w (n : ℝ) = ((wval f w n : ℕ) : ℝ) := by
    intro w hwL n hn
    induction w with
    | nil => rfl
    | cons a w ih =>
      show ((q a).map (Nat.castRingHom ℝ)).eval
        (kval (fun a y => ((q a).map (Nat.castRingHom ℝ)).eval y) w (n : ℝ)) = ((f a (wval f w n) : ℕ) : ℝ)
      rw [ih fun z hz => hwL z (List.mem_cons_of_mem _ hz),
        hN a (hwL a List.mem_cons_self) _ (hn.trans (le_wval hm w n))]
      exact eval_natCast_map (Nat.castRingHom ℝ) (q a) _
  have mem : ∀ ρ ∈ [tie1 (E ++ E), tie2 (E ++ E)], (∀ z ∈ ρ.1, z ∈ L) ∧ ∀ z ∈ ρ.2, z ∈ L := fun ρ hρ => by
    rw [hLd]
    rcases List.mem_cons.1 hρ with rfl | hρ
    · exact ⟨fun z hz => List.mem_append_left _ hz, fun z hz => List.mem_append_right _ (List.mem_append_left _ hz)⟩
    · rw [List.mem_singleton.1 hρ]
      exact ⟨fun z hz => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hz)),
        fun z hz => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hz))⟩
  obtain ⟨τ, hτ, k₀, hk₀, hstrict⟩ := hs N
  obtain ⟨m, hm1, h3⟩ := solves_of_tie (K := ℝ) hE (hasSucc_append_self hp0) (p := fun a => (q a).map (Nat.castRingHom ℝ))
    one_pos (fun a => kmono_of_nat (hq0 a)) (fun ρ hρ X => by
      obtain ⟨n, hn⟩ := exists_nat_ge X
      obtain ⟨y, hy, hxy⟩ := hw ρ hρ (max n N)
      have hyN := le_of_max_le_right hy
      refine ⟨(y : ℝ), hn.trans (Nat.cast_le.2 (le_of_max_le_left hy)), Nat.cast_nonneg _, ?_⟩
      rw [val _ (mem ρ hρ).2 _ hyN, val _ (mem ρ hρ).1 _ hyN]
      exact Nat.cast_le.2 hxy)
    ⟨τ, hτ, (k₀ : ℝ), Nat.cast_nonneg _, by
      rw [val _ (mem τ hτ).2 _ hk₀, val _ (mem τ hτ).1 _ hk₀]
      exact Nat.cast_lt.2 hstrict⟩
  exact ⟨fun ρ hρ z hz => hL z ((List.mem_append.mp hz).elim ((mem ρ hρ).1 z)
    ((mem ρ hρ).2 z)), m, hm1, solvesE_append_self.mp h3⟩

theorem posSolved_of_tail (hE0 : Pure E) (hp0 : HasSucc E) {f : ℕ → ℕ → ℕ}
    (hf : ∀ a, StrictMono (f a) ∧ ∃ g, IsExp g ∧ ∀ᶠ n in atTop, g n = f a n)
    (hw : ∀ ρ ∈ tieRules E, ∀ x, wval f ρ.2 x ≤ wval f ρ.1 x) {σ : List ℕ × List ℕ} (hσ : σ ∈ tieRules E)
    {N₀ : ℕ} (hlt : ∀ x, N₀ ≤ x → wval f σ.2 x < wval f σ.1 x) :
    PolOn E f ∧ PosSolved E := by
  apply posSolved_of_cofinal hE0 hp0 (growth_of_eventual hf)
  refine ⟨fun ρ hρ B => ⟨B, le_rfl, hw ρ hρ B⟩, ?_⟩
  exact fun B => ⟨σ, hσ, max B N₀, le_max_left _ _, hlt _ (le_max_right _ _)⟩

/-- If an exponential interpretation raises the value for no rule and one
rule decreases at every argument, then each letter of the rules has a polynomial for large arguments. -/
theorem polOn_of_expRemoves (hE : Pure E) (hp : HasSucc E) (f : ℕ → ℕ → ℕ)
    (hf : ∀ a, StrictMono (f a) ∧ IsExp (f a))
    (hw : ∀ ρ ∈ tieRules E, ∀ n, wval f ρ.2 n ≤ wval f ρ.1 n)
    (hs : ∃ ρ ∈ tieRules E, ∀ n, wval f ρ.2 n < wval f ρ.1 n) : PolOn E f := by
  obtain ⟨ρ, hρ, h⟩ := hs
  exact (posSolved_of_tail hE hp (f := f) (fun a => ⟨(hf a).1, f a, (hf a).2, Eventually.of_forall fun _ => rfl⟩)
    hw hρ (N₀ := 0) fun n _ => h n).1

theorem posSolved_of_expRemovesFrom (he : Pure E) (hp : HasSucc E) {c : ℕ} (h : ExpRemovesFrom c (tieRules E)) : PosSolved E := by
  obtain ⟨f, hf, hw, σ, hσ, hlt⟩ := h
  have hc : ∀ a x, c ≤ x → c ≤ f a x := fun a => (hf a).2.2
  refine (posSolved_of_tail he hp (f := cutId c f) (fun a => ⟨fun x y hxy => ?_, f a, (hf a).1, ?_⟩)
    (fun ρ hρ x => ?_) hσ (N₀ := c) fun x hx => ?_).2
  · show (if x < c then x else f a x) < if y < c then y else f a y
    by_cases hx : x < c
    · by_cases hy : y < c
      · rw [if_pos hx, if_pos hy]
        exact hxy
      · rw [if_pos hx, if_neg hy]
        exact hx.trans_le (hc a y (not_lt.1 hy))
    · have hy : ¬ y < c := fun hy => hx (hxy.trans hy)
      rw [if_neg hx, if_neg hy]
      exact (hf a).2.1 x y (not_lt.1 hx) hxy
  · exact eventually_atTop.2 ⟨c, fun n hn => (if_neg (not_lt.2 hn)).symm⟩
  · by_cases hx : x < c
    · rw [wval_cutId_below ρ.2 hx, wval_cutId_below ρ.1 hx]
    · rw [(wval_cutId hc ρ.2 (not_lt.1 hx)).2, (wval_cutId hc ρ.1 (not_lt.1 hx)).2]
      exact hw ρ hρ x (not_lt.1 hx)
  · rw [(wval_cutId hc σ.2 hx).2, (wval_cutId hc σ.1 hx).2]
    exact hlt x hx

/-- Orientation and removal are equivalent to a solution in positive
integers, for functions on the natural numbers and for functions on the integers from `c` on. -/
theorem tieRules_exp_iff (he : Pure E) (hp : HasSucc E) :
    (ExpOriented (tieRules E) ↔ PosSolved E) ∧ (ExpRemoves (tieRules E) ↔ PosSolved E) ∧
    ∀ c, (ExpOrientedFrom c (tieRules E) ↔ PosSolved E) ∧ (ExpRemovesFrom c (tieRules E) ↔ PosSolved E) := by
  have a : ExpOriented (tieRules E) → ExpRemoves (tieRules E) := expRemoves_of_exp (List.cons_ne_nil _ _)
  have b : ExpRemoves (tieRules E) → PosSolved E := fun h => posSolved_of_expRemovesFrom he hp (expRemovesFrom_zero h)
  have m : PosSolved E → ExpOriented (tieRules E) := fun h => exp_of_nat (natPoly_of_posSolved he h)
  refine ⟨⟨fun h => b (a h), m⟩, ⟨b, fun h => a (m h)⟩, fun c => ?_⟩
  have a' : ExpOrientedFrom c (tieRules E) → ExpRemovesFrom c (tieRules E) :=
    expRemovesFrom_of_oriented (List.cons_ne_nil _ _)
  have b' : ExpRemovesFrom c (tieRules E) → PosSolved E := posSolved_of_expRemovesFrom he hp
  have m' : PosSolved E → ExpOrientedFrom c (tieRules E) := fun h => expFrom_of_nat c (natPoly_of_posSolved he h)
  exact ⟨⟨fun h => b' (a' h), m'⟩, ⟨b', fun h => a' (m' h)⟩⟩

theorem posSolved_of_polyRemoves (he0 : Pure E) (hp0 : HasSucc E) (h : PolyRemoves (tieRules E)) : PosSolved E := by
  obtain ⟨f, hf, hw, σ, hσ, x0, hlt⟩ := h
  have hm : ∀ a, StrictMono (f a) := fun a => (hf a).1
  choose p hp using fun a => (hf a).2
  choose Y hY using fun a => shiftP_kmono (hm a) (hp a)
  obtain ⟨L, hL⟩ : ∃ L : List ℕ, ∀ ρ ∈ tieRules E, (∀ z ∈ ρ.1, z ∈ L) ∧ ∀ z ∈ ρ.2, z ∈ L :=
    ⟨(tieRules E).flatMap fun ρ => ρ.1 ++ ρ.2, fun ρ hρ =>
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
  obtain ⟨m, hm1, h3⟩ := solves_of_tie (K := ℝ) (pure_append_self he0) (hasSucc_append_self hp0) (p := q) one_pos hq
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
  exact ⟨m, hm1, solvesE_append_self.mp h3⟩

theorem sysKPoly_of_posSolved {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (he0 : Pure E) (h : PosSolved E) : SysKPoly K (tieRules E) := by
  obtain ⟨m, hm, he⟩ := h
  obtain ⟨μ, hμ, h0, h1, hs⟩ := solves_norm (pure_append_self he0) hm (solvesE_append_self.mpr he)
  refine ⟨1, one_pos, monP μ (tot μ (E ++ E)) 1, fun a => ⟨fun t ht => ?_, fun t u ht htu => ?_⟩, fun ρ hρ t ht => ?_⟩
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
    obtain ⟨s, h3⟩ := tie_model (R := K) (pure_append_self he0) h0 h1 hs hρ
    obtain ⟨k1, k2⟩ := h3 (t + 1)
    have hD : 1 ≤ tot μ (E ++ E) * tot μ (E ++ E) := Nat.mul_pos (tot_pos hμ _) (tot_pos hμ _)
    let ν : ℕ → ℕ := fun _ => tot μ (E ++ E) * tot μ (E ++ E)
    have g1 := (monF_facts (R := K) (μ := ν) (A := s) (B := 1) (fun _ => hD) 5).2 (2 * (t + 1) + 3) (2 * (t + 1 + 3))
      (by linarith) (by linarith)
    have g2 := (monF_facts (R := K) (μ := ν) (A := s) (B := 1) (fun _ => hD) 0).2 _ _
      (one_le_pow₀ (by linarith : (1 : K) ≤ 2 * (t + 1) + 3) : (1 : K) ≤ (2 * (t + 1) + 3) ^ (ν 5)) g1
    have g3 : 2 ^ s * (2 * (t + 1) + 3) ^ (tot μ (E ++ E) * tot μ (E ++ E)) + 1 ≤
      2 ^ s * (2 * (t + 1 + 3)) ^ (tot μ (E ++ E) * tot μ (E ++ E)) := g2
    linarith

/-- Orientation and removal are equivalent to a solution in positive integers, for
polynomials with natural coefficients, for polynomial interpretations over the natural numbers and for
polynomials over an ordered field. -/
theorem tieRules_poly_iff (K : Type*) [NormedField K] [LinearOrder K] [IsStrictOrderedRing K]
    [OrderTopology K] [Archimedean K] (he0 : Pure E) (hp0 : HasSucc E) :
    (NatPolyOriented (tieRules E) ↔ PosSolved E) ∧ (PolyOriented (tieRules E) ↔ PosSolved E) ∧
    (PolyRemoves (tieRules E) ↔ PosSolved E) ∧ (SysKPoly K (tieRules E) ↔ PosSolved E) ∧
    (KRemoves K (tieRules E) ↔ PosSolved E) := by
  have a : PolyOriented (tieRules E) → PolyRemoves (tieRules E) := polyRemoves_of_poly (List.cons_ne_nil _ _)
  have b := posSolved_of_polyRemoves he0 hp0
  have u : PosSolved E → PolyOriented (tieRules E) := fun h => polyOriented_of_nat (natPoly_of_posSolved he0 h)
  have d : SysKPoly K (tieRules E) → KRemoves K (tieRules E) := kRemoves_of_sys (List.cons_ne_nil _ _)
  have e : KRemoves K (tieRules E) → PosSolved E := by
    intro h
    obtain ⟨m, hm, hs⟩ := solves_of_removal (pure_append_self he0) (hasSucc_append_self hp0) h
    exact ⟨m, hm, solvesE_append_self.mp hs⟩
  exact ⟨⟨fun h => b (a (polyOriented_of_nat h)), natPoly_of_posSolved he0⟩, ⟨fun h => b (a h), u⟩,
    ⟨b, fun h => a (u h)⟩, ⟨fun h => e (d h), sysKPoly_of_posSolved he0⟩, ⟨e, fun h => d (sysKPoly_of_posSolved he0 h)⟩⟩

section GeneralLevels

variable {f U V : ℕ → ℕ}

theorem lv_both_of_tendsto {i : ℕ} (hf : StrictMono f) (hc : Pol f ∨ Fast f) (hU : Tendsto U atTop atTop) (h : Lv i U V) :
    Lv i (fun x => f (U x)) fun x => f (V x) := by
  have hs : Scl f := by
    rcases hc with hc | hc
    · rcases hc.cases with ⟨c, N, hN⟩ | ⟨_, h2⟩
      · have h1 := hf (Nat.lt_succ_self N)
        rw [hN N le_rfl, hN (N + 1) (Nat.le_succ N)] at h1
        exact absurd h1 (lt_irrefl _)
      · exact h2
    · exact hc.scl
  match i, h with
  | 0, h =>
    filter_upwards [show ∀ᶠ x in atTop, U x + 1 ≤ V x from h] with x h1
    exact (add_le_of_strictMono hf (U x) 1).trans (hf.monotone h1)
  | 1, h =>
    intro B
    filter_upwards [(show ∀ B, ∀ᶠ x in atTop, U x + B ≤ V x from h) B] with x h1
    exact (add_le_of_strictMono hf (U x) B).trans (hf.monotone h1)
  | 2, h =>
    intro B
    obtain ⟨K, _, h2⟩ := hs B
    filter_upwards [(show ∀ B, ∀ᶠ x in atTop, B * U x ≤ V x from h) K, hU.eventually h2] with x h1 h3
    exact h3.trans (hf.monotone h1)
  | i + 3, h =>
    have h' : ∀ k, ∀ᶠ x in atTop, U x ^ k ≤ V x := h
    intro k
    rcases hc with hc | hc
    · obtain ⟨c, h2⟩ := hc.up
      filter_upwards [h' (c * k), hU.eventually h2] with x h1 h3
      calc f (U x) ^ k ≤ (U x ^ c) ^ k := Nat.pow_le_pow_left h3 k
        _ = U x ^ (c * k) := (pow_mul _ _ _).symm
        _ ≤ V x := h1
        _ ≤ f (V x) := self_le_of_strictMono hf _
    · obtain ⟨K, _, h2⟩ := hc.2.2 k
      filter_upwards [h' 2, hU.eventually h2, hU.eventually (eventually_ge_atTop K)] with x h1 h3 h4
      refine h3.trans (hf.monotone (le_trans ?_ h1))
      rw [sq]
      exact Nat.mul_le_mul_right _ h4

theorem lv_raise_of_tendsto {i : ℕ} (hi : i ≤ 2) (hf : StrictMono f) (hc : Fast f) (hU : Tendsto U atTop atTop) (h : Lv i U V) :
    Lv (i + 1) (fun x => f (U x)) fun x => f (V x) := by
  match i, hi, h with
  | 0, _, h =>
    intro B
    obtain ⟨ρ, hρ, h2⟩ := hc.2.1
    obtain ⟨B', hB'⟩ := exists_nat_ge ((B : ℝ) / (ρ - 1))
    filter_upwards [show ∀ᶠ x in atTop, U x + 1 ≤ V x from h, hU.eventually h2, hU.eventually (hc.large B')] with x h1 h3 h4
    have h5 : (0 : ℝ) < ρ - 1 := sub_pos.2 hρ
    have h6 : (B : ℝ) ≤ (ρ - 1) * f (U x) := by
      rw [div_le_iff₀ h5] at hB'
      have h7 : (B' : ℝ) ≤ f (U x) := Nat.cast_le.2 h4
      nlinarith
    have h8 : ((f (U x) + B : ℕ) : ℝ) ≤ f (U x + 1) := by
      push_cast
      nlinarith
    exact (Nat.cast_le.1 h8).trans (hf.monotone h1)
  | 1, _, h =>
    intro B
    obtain ⟨ρ, hρ, h2⟩ := hc.2.1
    obtain ⟨N, hN⟩ := eventually_atTop.1 h2
    have key : ∀ j n, N ≤ n → ρ ^ j * f n ≤ f (n + j) := by
      intro j
      induction j with
      | zero =>
        intro n _
        rw [pow_zero, one_mul, Nat.add_zero]
      | succ j ih =>
        intro n hn
        calc ρ ^ (j + 1) * f n = ρ * (ρ ^ j * f n) := by rw [pow_succ']; ring
          _ ≤ ρ * f (n + j) := mul_le_mul_of_nonneg_left (ih n hn) (zero_le_one.trans hρ.le)
          _ ≤ f (n + (j + 1)) := hN (n + j) (by omega)
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (B : ℝ) hρ
    filter_upwards [(show ∀ B, ∀ᶠ x in atTop, U x + B ≤ V x from h) j, hU.eventually (eventually_ge_atTop N)] with x h1 h3
    have h4 : ((B * f (U x) : ℕ) : ℝ) ≤ f (U x + j) := by
      push_cast
      exact (mul_le_mul_of_nonneg_right hj.le (Nat.cast_nonneg _)).trans (key j _ h3)
    exact (Nat.cast_le.1 h4).trans (hf.monotone h1)
  | 2, _, h =>
    intro k
    obtain ⟨K, _, h2⟩ := hc.2.2 k
    filter_upwards [(show ∀ B, ∀ᶠ x in atTop, B * U x ≤ V x from h) K, hU.eventually h2] with x h1 h3
    exact h3.trans (hf.monotone h1)

theorem lv_left_of_tendsto (hc : Pol f) (hU : Tendsto U atTop atTop) (h : Lv 3 U V) : Lv 3 (fun x => f (U x)) V := by
  have h' : ∀ k, ∀ᶠ x in atTop, U x ^ k ≤ V x := h
  intro k
  obtain ⟨c, h2⟩ := hc.up
  filter_upwards [h' (c * k), hU.eventually h2] with x h1 h3
  calc f (U x) ^ k ≤ (U x ^ c) ^ k := Nat.pow_le_pow_left h3 k
    _ = U x ^ (c * k) := (pow_mul _ _ _).symm
    _ ≤ V x := h1

/-- The relations between two functions and the effect of one letter, if the first function tends to
infinity. -/
theorem levels_of_tendsto {i : ℕ} (hf : StrictMono f) (hx : IsExp f)
    (hu : Tendsto U atTop atTop) (h : Lv i U V) :
    Lv i (fun n => f (U n)) (fun n => f (V n)) ∧
    Lv i U (fun n => f (V n)) ∧
    (¬Pol f → i ≤ 2 → Lv (i+1) (fun n => f (U n)) (fun n => f (V n))) ∧
    (Pol f → i = 3 → Lv 3 (fun n => f (U n)) V) := by
  have hp := pol_or_fast hx
  refine ⟨lv_both_of_tendsto hf hp hu h, Lv.right h (fun x => self_le_of_strictMono hf _),
          fun hn hi => lv_raise_of_tendsto hi hf (hp.resolve_left hn) hu h, ?_⟩
  rintro hg rfl
  exact lv_left_of_tendsto hg hu h

end GeneralLevels

/-- The equivalences for the removal of a rule that decreases at every
argument. -/
theorem general_removesAll_iff (E : List Eqn) (he : Pure E) (hp : HasSucc E)
    (K : Type*) [NormedField K] [LinearOrder K] [IsStrictOrderedRing K]
    [OrderTopology K] [Archimedean K] :
    (LinRemovesAll (squareRules E) ↔ PosSolved E) ∧ (PolyRemovesAll (tieRules E) ↔ PosSolved E) ∧
    (KRemovesAll K (tieRules E) ↔ PosSolved E) := by
  have neD : squareRules E ≠ [] := List.cons_ne_nil _ _
  have neT : tieRules E ≠ [] := List.cons_ne_nil _ _
  obtain ⟨l1, l2⟩ := squareRules_iff he hp
  obtain ⟨_, p1, p2, f1, f2⟩ := tieRules_poly_iff K he hp
  exact ⟨⟨fun h => l2.mp ((linRemovesAll_between neD).2 h), fun h => (linRemovesAll_between neD).1 (l1.mpr h)⟩,
    ⟨fun h => p2.mp ((polyRemovesAll_between neT).2 h), fun h => (polyRemovesAll_between neT).1 (p1.mpr h)⟩,
    ⟨fun h => f2.mp ((kRemovesAll_between K neT).2 h), fun h => (kRemovesAll_between K neT).1 (f1.mpr h)⟩⟩

/-- The same if the bound `c` is a part of the interpretation. -/
theorem tieRules_exists_from_iff (E : List Eqn) (he : Pure E) (hp : HasSucc E) :
    ((∃ c, ExpOrientedFrom c (tieRules E)) ↔ PosSolved E) ∧
    ((∃ c, ExpRemovesFrom c (tieRules E)) ↔ PosSolved E) := by
  have h := (tieRules_exp_iff he hp).2.2
  constructor
  · exact ⟨fun ⟨c, hc⟩ => (h c).1.mp hc, fun hs => ⟨0, (h 0).1.mpr hs⟩⟩
  · exact ⟨fun ⟨c, hc⟩ => (h c).2.mp hc, fun hs => ⟨0, (h 0).2.mpr hs⟩⟩

end General

/-! ## Polynomials for large arguments -/

section Tail

set_option maxHeartbeats 850000

/-- The polynomial is not constant, the leading coefficient is positive, and a linear polynomial has a slope of at
least one. -/
def TailRising (p : ℝ[X]) : Prop :=
  0 < p.natDegree ∧ 0 < p.leadingCoeff ∧ (p.natDegree = 1 → 1 ≤ p.leadingCoeff)

/-- The function increases at least as fast as the identity for large arguments. -/
def RisesFrom (g : ℝ → ℝ) : Prop :=
  ∃ Y, ∀ x y, Y ≤ x → x ≤ y → y - x ≤ g y - g x

theorem tailRising_linear {p : ℝ[X]} (hp : TailRising p) (h1 : p.natDegree = 1) :
    1 ≤ p.leadingCoeff ∧ ∀ y, p.eval y = p.leadingCoeff * y + p.eval 0 := by
  refine ⟨hp.2.2 h1, ?_⟩
  obtain ⟨r, s, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one h1.le
  have hr : (C r * X + C s : ℝ[X]).leadingCoeff = r := by
    rw [leadingCoeff, h1, coeff_add, coeff_C_mul, coeff_X_one, coeff_C_succ, mul_one, add_zero]
  have ev : ∀ y, (C r * X + C s : ℝ[X]).eval y = r * y + s := fun y => by
    rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
  intro y
  rw [ev, ev, hr, mul_zero, zero_add]

theorem risesFrom_of_tailRising {p : ℝ[X]} (hp : TailRising p) : RisesFrom (fun x => p.eval x) := by
  have hd := hp.1
  have hl := hp.2.1
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, ∀ x, Y ≤ x → 1 ≤ p.derivative.eval x := by
    by_cases h1 : p.natDegree = 1
    · have hc := hp.2.2 h1
      obtain ⟨r, s, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one h1.le
      have hr : (C r * X + C s : ℝ[X]).leadingCoeff = r := by
        rw [leadingCoeff, h1, coeff_add, coeff_C_mul, coeff_X_one, coeff_C_succ, mul_one, add_zero]
      refine ⟨0, fun x _ => ?_⟩
      rw [derivative_add, derivative_C_mul, derivative_X, derivative_C, mul_one, add_zero, eval_C, ← hr]
      exact hc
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

theorem large_wordval {p : ℕ → ℝ[X]} (hp : ∀ a, TailRising (p a)) (w : List ℕ) (Y : ℝ) :
    ∃ X, ∀ x, X ≤ x → Y ≤ kval (fun a y => (p a).eval y) w x := by
  induction w generalizing Y with
  | nil => exact ⟨Y, fun _ h => h⟩
  | cons a w ih =>
    obtain ⟨Z, hZ⟩ := klarge_of_lead (hp a).1 (hp a).2.1.le Y
    obtain ⟨X, hX⟩ := ih Z
    exact ⟨X, fun x hx => hZ _ (hX x hx)⟩

theorem far_apply {F G g : ℝ → ℝ} (hg : RisesFrom g)
    (hF : ∀ Y, ∃ X, ∀ x, X ≤ x → Y ≤ F x) (d : KFar F G) :
    KFar (fun x => g (F x)) (fun x => g (G x)) := by
  intro B
  obtain ⟨Y, hy⟩ := hg
  obtain ⟨X, hx⟩ := hF Y
  obtain ⟨Z, hz⟩ := d (max B 0)
  refine ⟨max X Z, fun x hxz => ?_⟩
  have h1 := hz x (le_of_max_le_right hxz)
  have h2 : F x ≤ G x := (le_add_of_nonneg_right (le_max_right B 0)).trans h1
  have h3 := hy _ _ (hx x (le_of_max_le_left hxz)) h2
  linarith [le_max_left B 0]

theorem tail_states {f : ℕ → ℝ → ℝ} {A : ℕ → Prop} {k : ℝ → ℕ → ℝ} {e g : ℕ → ℝ}
    (large : ∀ (w : List ℕ) (Y : ℝ), ∃ X, ∀ x, X ≤ x → Y ≤ kval f w x)
    (hf : ∀ a, RisesFrom (f a)) (hA : ∀ a, A a → ∀ y, f a y = y + e a) (hkA : ∀ M a, A a → k M a = 1)
    (hz : ∀ z, ¬ A z → (∃ c b, 1 ≤ c ∧ (∀ y, f z y = c * y + b) ∧ ∀ M, k M z = c) ∨
      ((∀ t, 0 < t → ∀ B, ∃ Y, ∀ y, Y ≤ y → f z y + B ≤ f z (y + t)) ∧ ∀ M, k M z = M))
    (hg : ∀ a, A a → g a = e a) (hg0 : ∀ z, ¬ A z → g z = 0) {u v : List ℕ} (h : Al A u v) :
    (∃ t : ℝ, (∀ x, 0 ≤ x → kval f v x = kval f u x + t) ∧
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
        exact Or.inr (Or.inl ⟨far_apply (hf z) (large u) h1,
          h2.mul fun M _ => (h4 M).symm ▸ hc⟩)
      · rw [h5 u, h5 v]
        exact Or.inr (Or.inr ⟨far_apply (hf z) (large v) h1,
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
        exact Or.inr (Or.inl ⟨far_apply (hf z) (large u) h1, h2.mul fun M hM => hM⟩)
      · rw [h6 u, h6 v]
        exact Or.inr (Or.inr ⟨far_apply (hf z) (large v) h1, h2.mul fun M hM => hM⟩)

theorem compare_leading {p : ℕ → ℝ[X]} (hp : ∀ a, TailRising (p a))
    {u v : List ℕ} (h : WeakK p u v) :
    (v.map fun a => (p a).natDegree).prod ≤ (u.map fun a => (p a).natDegree).prod ∧
    ((v.map fun a => (p a).natDegree).prod = (u.map fun a => (p a).natDegree).prod →
      leadW (fun a => (p a).leadingCoeff) (fun a => (p a).natDegree) v ≤
        leadW (fun a => (p a).leadingCoeff) (fun a => (p a).natDegree) u) := by
  have hd : ∀ a, 0 < (p a).natDegree := fun a => (hp a).1
  have hl : ∀ a, 0 < (p a).leadingCoeff := fun a => (hp a).2.1
  have hv : 0 < (kpoly p v).leadingCoeff := by
    rw [kpoly_leadW hd]
    exact leadW_pos hl _ v
  constructor
  · by_contra h1
    rw [← kpoly_natDegree, ← kpoly_natDegree] at h1
    obtain ⟨Y, hY⟩ := ev_lt_of_degree hv (not_le.1 h1)
    obtain ⟨x, hx, _, h3⟩ := h Y
    rw [kpoly_eval, kpoly_eval] at h3
    exact absurd h3 (not_le.2 (hY x hx))
  · intro he
    by_contra h1
    rw [← kpoly_leadW hd, ← kpoly_leadW hd] at h1
    rw [← kpoly_natDegree, ← kpoly_natDegree] at he
    obtain ⟨Y, hY⟩ := ev_lt_of_lead he.symm (by
      rw [kpoly_natDegree]
      exact prod_pos_map hd v) (not_le.1 h1)
    obtain ⟨x, hx, _, h3⟩ := h Y
    rw [kpoly_eval, kpoly_eval] at h3
    exact absurd h3 (not_le.2 (hY x hx))

theorem compare_large_slopes {p : ℕ → ℝ[X]} (hp : ∀ a, TailRising (p a))
    (h0 : ∀ y, (p 0).eval y = y + (p 0).eval 0) (h1 : ∀ y, (p 1).eval y = y + (p 1).eval 0) {u v : List ℕ}
    (hu : unk u = unk v) (hw : WeakK p u v) :
    ∃ M0 : ℝ, ∀ M, M0 ≤ M →
      qVal (slopeK p M) (low fun a => (p a).eval 0) v 0 ≤ qVal (slopeK p M) (low fun a => (p a).eval 0) u 0 ∧
      (qVal (slopeK p M) (low fun a => (p a).eval 0) v 0 = qVal (slopeK p M) (low fun a => (p a).eval 0) u 0 →
        ∀ x, 0 ≤ x → kval (fun a y => (p a).eval y) v x = kval (fun a y => (p a).eval y) u x) := by
  have hfil : ∀ w : List ℕ, (w.filter fun x => decide (¬ x < 2)) = unk w := fun w =>
    List.filter_congr fun x _ => decide_eq_decide.2 not_lt
  have hal : Al (fun a => a < 2) u v := al_of_filter u v (by rw [hfil, hfil, hu])
  have hA : ∀ a, a < 2 → ∀ y, (p a).eval y = y + (p a).eval 0 := fun a ha => by
    match a with
    | 0 => exact h0
    | 1 => exact h1
    | a + 2 => omega
  have hz : ∀ z, ¬ z < 2 → (∃ c b, 1 ≤ c ∧ (∀ y, (p z).eval y = c * y + b) ∧ ∀ M, slopeK p M z = c) ∨
      ((∀ t, 0 < t → ∀ B, ∃ Y, ∀ y, Y ≤ y → (p z).eval y + B ≤ (p z).eval (y + t)) ∧ ∀ M, slopeK p M z = M) :=
    fun z hz2 => by
      obtain ⟨d1, d2⟩ := And.intro (hp z).1 (hp z).2.1
      by_cases hd : (p z).natDegree = 1
      · obtain ⟨e1, e2⟩ := tailRising_linear (hp z) hd
        exact Or.inl ⟨_, _, e1, e2, fun M => by rw [slopeK, if_neg hz2, if_pos hd]⟩
      · exact Or.inr ⟨fun t ht B => big_of_degree (by omega) d2 ht B, fun M => by rw [slopeK, if_neg hz2, if_neg hd]⟩
  rcases tail_states (f := fun a y => (p a).eval y) (A := fun a => a < 2) (k := slopeK p)
      (e := fun a => (p a).eval 0) (g := low fun a => (p a).eval 0) (large_wordval hp) (fun a => risesFrom_of_tailRising (hp a)) hA (fun M a ha => if_pos ha) hz
      (fun a ha => if_pos ha) (fun z hz2 => if_neg hz2) hal with ⟨t, a1, a2⟩ | ⟨a1, _⟩ | ⟨_, a2⟩
  · obtain ⟨y, _, hy, h2⟩ := hw 0
    rw [a1 y hy] at h2
    refine ⟨0, fun M _ => ⟨by rw [a2 M]; linarith, fun h3 x hx => ?_⟩⟩
    rw [a2 M] at h3
    have h4 : t = 0 := by linarith
    rw [a1 x hx, h4, add_zero]
  · exfalso
    obtain ⟨X, hX⟩ := a1 1
    obtain ⟨y, hy, _, h3⟩ := hw X
    have h2 := hX y hy
    linarith
  · obtain ⟨X, hX⟩ := a2 1
    refine ⟨X, fun M hM => ?_⟩
    have h2 : qVal (slopeK p M) (low fun a => (p a).eval 0) v 0 + 1 ≤
      qVal (slopeK p M) (low fun a => (p a).eval 0) u 0 := hX M hM
    exact ⟨by linarith, fun h3 => by exfalso; linarith⟩

/-- The polynomials rise, and the polynomials of the two markers are at
least the identity for large arguments. If neither rule raises the value for arbitrarily large arguments, then
the equations have a solution in positive integers, or both sides of both rules have the same polynomial. -/
theorem ties_or_posSolved {E : List Eqn} (hE : Pure E) (hplus : ∃ e ∈ E, e.1 = true)
    {p : ℕ → ℝ[X]} (hp : ∀ a, TailRising (p a))
    (ma : ∃ Y : ℝ, ∀ y, Y ≤ y → y ≤ (p 0).eval y)
    (mb : ∃ Y : ℝ, ∀ y, Y ≤ y → y ≤ (p 1).eval y)
    (hw : ∀ ρ ∈ [tie1 E, tie2 E], WeakK p ρ.1 ρ.2) :
    (∃ m : ℕ → ℕ, (∀ a, 1 ≤ m a) ∧ SolvesE m E) ∨
    (∀ ρ ∈ [tie1 E, tie2 E], kpoly p ρ.1 = kpoly p ρ.2) := by
  have hd : ∀ a, 1 ≤ (p a).natDegree := fun a => (hp a).1
  have hl : ∀ a, 0 < (p a).leadingCoeff := fun a => (hp a).2.1
  have w1 := hw (tie1 E) List.mem_cons_self
  have w2 := hw (tie2 E) (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨d1, l1⟩ := compare_leading hp w1
  obtain ⟨d2, l2⟩ := compare_leading hp w2
  obtain ⟨u1, u2⟩ := unk_ties hE
  have A1 : ∀ {u v : List ℕ}, unk u = unk v →
      (v.map fun a => (p a).natDegree).prod ≤ (u.map fun a => (p a).natDegree).prod →
      qVal (fun _ => (1 : ℝ)) (low fun a => Real.log ((p a).natDegree : ℝ)) v 0 ≤
        qVal (fun _ => (1 : ℝ)) (low fun a => Real.log ((p a).natDegree : ℝ)) u 0 := fun {u v} hu hle => by
    have h1 := Real.log_le_log (Nat.cast_pos.2 (prod_pos_map hd v)) (Nat.cast_le (α := ℝ).2 hle)
    rw [log_prod hd, log_prod hd, qVal_split rfl rfl v, qVal_split rfl rfl u, hu] at h1
    linarith
  have D1 := (tie_core (m := fun _ => (1 : ℝ)) (c := fun a => Real.log ((p a).natDegree : ℝ)) (fun _ => le_rfl)
    rfl rfl (Real.log_nonneg (Nat.one_le_cast.2 (hd 0))) (Real.log_nonneg (Nat.one_le_cast.2 (hd 1))) hE
    (A1 u1 d1) (A1 u2 d2)).2
  have one_of_log : ∀ {n : ℕ}, 1 ≤ n → Real.log (n : ℝ) = 0 → n = 1 := fun {n} hn h1 => by
    by_contra h2
    have h3 : 1 < n := lt_of_le_of_ne hn (Ne.symm h2)
    exact absurd h1 (Real.log_pos (Nat.one_lt_cast.2 h3)).ne'
  obtain ⟨e0, e1⟩ : (p 0).natDegree = 1 ∧ (p 1).natDegree = 1 := by
    rcases D1 with ⟨h3, h4⟩ | h3
    · exact ⟨one_of_log (hd 0) h3, one_of_log (hd 1) h4⟩
    · exfalso
      obtain ⟨e, he, h5⟩ := hplus
      have h6 := h3 e he
      unfold kX kV at h6
      rw [h5, List.map_const', List.map_const', List.prod_replicate, List.prod_replicate, one_pow, one_pow,
        cond_true] at h6
      norm_num at h6
  by_cases hs : SolvesE (fun a => (p a).natDegree) E
  · exact Or.inl ⟨_, hd, hs⟩
  right
  obtain ⟨α1, f0⟩ := tailRising_linear (hp 0) e0
  obtain ⟨β1, f1⟩ := tailRising_linear (hp 1) e1
  let F : ℝ →+*o ℝ := LinearOrderedField.inducedOrderRingHom ℝ ℝ
  let f : ℝ →+* ℝ := F
  have fmono : StrictMono f := (OrderHomClass.mono F).strictMono_of_injective f.injective
  have fpos : ∀ a, 0 < f ((p a).leadingCoeff) := fun a => by
    have h1 := fmono (hl a)
    rwa [map_zero] at h1
  have fone : ∀ {y : ℝ}, 1 ≤ y → 1 ≤ f y := fun {y} hy => by
    have h1 := fmono.monotone hy
    rwa [map_one] at h1
  have same : ∀ {u v : List ℕ}, unk u = unk v →
      (v.map fun a => (p a).natDegree).prod = (u.map fun a => (p a).natDegree).prod := fun {u v} hu => by
    rw [prod_split (fun a => (p a).natDegree) v, prod_split (fun a => (p a).natDegree) u, hu]
    simp only [e0, e1, one_pow]
  have k0 : ((p 0).natDegree : ℝ) = 1 := by rw [e0, Nat.cast_one]
  have k1 : ((p 1).natDegree : ℝ) = 1 := by rw [e1, Nat.cast_one]
  have A2 : ∀ {u v : List ℕ}, unk u = unk v →
      leadW (fun a => (p a).leadingCoeff) (fun a => (p a).natDegree) v ≤
        leadW (fun a => (p a).leadingCoeff) (fun a => (p a).natDegree) u →
      qVal (fun a => ((p a).natDegree : ℝ)) (low fun a => Real.log (f ((p a).leadingCoeff))) v 0 ≤
        qVal (fun a => ((p a).natDegree : ℝ)) (low fun a => Real.log (f ((p a).leadingCoeff))) u 0 :=
    fun {u v} hu hle => by
      obtain ⟨g1, g2⟩ := log_leadW f fpos (fun a => (p a).natDegree) v
      have g3 := (log_leadW f fpos (fun a => (p a).natDegree) u).2
      have h1 := Real.log_le_log g1 (fmono.monotone hle)
      rw [g2, g3, qVal_split (m := fun a => ((p a).natDegree : ℝ)) k0 k1 v,
        qVal_split (m := fun a => ((p a).natDegree : ℝ)) k0 k1 u, hu] at h1
      linarith
  have D2 := (tie_core (m := fun a => ((p a).natDegree : ℝ)) (c := fun a => Real.log (f ((p a).leadingCoeff)))
    (fun a => Nat.one_le_cast.2 (hd a)) k0 k1
    (Real.log_nonneg (fone α1)) (Real.log_nonneg (fone β1)) hE (A2 u1 (l1 (same u1))) (A2 u2 (l2 (same u2)))).2
  have one_of_log' : ∀ {y : ℝ}, 1 ≤ y → Real.log (f y) = 0 → y = 1 := fun {y} hy h1 => by
    by_contra h2
    have h3 : 1 < f y := by
      have h4 := fmono (lt_of_le_of_ne hy (Ne.symm h2))
      rwa [map_one] at h4
    exact absurd h1 (Real.log_pos h3).ne'
  obtain ⟨a0, a1⟩ : (p 0).leadingCoeff = 1 ∧ (p 1).leadingCoeff = 1 := by
    rcases D2 with ⟨h3, h4⟩ | h3
    · exact ⟨one_of_log' α1 h3, one_of_log' β1 h4⟩
    · refine absurd (fun e he => ?_) hs
      have h6 := h3 e he
      unfold kX kV at h6
      rw [cast_prod_map, cast_prod_map] at h6
      cases hb : e.1
      · rw [hb, cond_false, zero_add] at h6
        rw [cond_false, Nat.zero_add]
        exact_mod_cast h6
      · rw [hb, cond_true] at h6
        rw [cond_true]
        exact_mod_cast h6
  have t0 : ∀ y, (p 0).eval y = y + (p 0).eval 0 := fun y => by
    rw [f0 y, a0, one_mul]
  have t1 : ∀ y, (p 1).eval y = y + (p 1).eval 0 := fun y => by
    rw [f1 y, a1, one_mul]
  obtain ⟨M1, s1⟩ := compare_large_slopes hp t0 t1 u1 w1
  obtain ⟨M2, s2⟩ := compare_large_slopes hp t0 t1 u2 w2
  obtain ⟨M, m1, m2, m3⟩ : ∃ M : ℝ, M1 ≤ M ∧ M2 ≤ M ∧ 1 ≤ M :=
    ⟨max (max M1 M2) 1, (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  have hm : ∀ a, 1 ≤ slopeK p M a := fun a => by
    unfold slopeK
    split_ifs with h1 h2
    · exact le_rfl
    · exact (tailRising_linear (hp a) h2).1
    · exact m3
  obtain ⟨y0, hy0⟩ := ma
  obtain ⟨y1, hy1⟩ := mb
  have q0 := hy0 y0 le_rfl
  have q1 := hy1 y1 le_rfl
  rw [t0 y0] at q0
  rw [t1 y1] at q1
  have d0 : 0 ≤ (p 0).eval 0 := by linarith
  have d1' : 0 ≤ (p 1).eval 0 := by linarith
  have D3 := (tie_core (m := slopeK p M) (c := fun a => (p a).eval 0) hm rfl rfl d0 d1' hE (s1 M m1).1 (s2 M m2).1).1
  intro ρ hρ
  have heq : ∀ x, 0 ≤ x → kval (fun a y => (p a).eval y) ρ.2 x = kval (fun a y => (p a).eval y) ρ.1 x := by
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact (s1 M m1).2 D3.1
    · rw [List.mem_singleton.mp hρ]
      exact (s2 M m2).2 D3.2
  refine eq_of_infinite_eval_eq _ _
    (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℝ)) (Nat.cast_injective (R := ℝ)) fun n => ?_)
  show (kpoly p ρ.1).eval (n : ℝ) = (kpoly p ρ.2).eval (n : ℝ)
  rw [← kpoly_eval, ← kpoly_eval]
  exact (heq _ (Nat.cast_nonneg n)).symm

end Tail

end ObservationBoundary.Meta.MatrixTermination
