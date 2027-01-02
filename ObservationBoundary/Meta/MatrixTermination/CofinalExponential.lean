/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.GeneralEquations
import ObservationBoundary.Meta.MatrixTermination.OneRuleExponential

set_option autoImplicit false

/-!
# Unbounded tests for one and two string rules

The inputs witnessing weak comparison need not coincide, and the strict rule can vary.
The predicate records comparisons only. The construction has an independent proof of termination.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Filter

/-- Existence of a common growth assignment with unbounded comparison witnesses. -/
def CofinalDrop (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ f, GrowthProfile f ∧ CofinalComparisons f rs

/-- A strict comparison on any tail supplies the required unbounded witnesses. -/
theorem cofinal_of_removal {rs : List (List ℕ × List ℕ)} {c : ℕ}
    (h : ExpRemovesFrom c rs) : CofinalDrop rs := by
  obtain ⟨f, hf, hw, σ, hσ, hs⟩ := h
  have hc : ∀ a x, c ≤ x → c ≤ f a x := fun a => (hf a).2.2
  have hm : ∀ a, StrictMono (cutId c f a) := fun a x y hxy => by
    unfold cutId
    by_cases hx : x < c
    · by_cases hy : y < c
      · rw [if_pos hx, if_pos hy]
        exact hxy
      · rw [if_pos hx, if_neg hy]
        exact hx.trans_le (hc a y (not_lt.1 hy))
    · rw [if_neg hx, if_neg (show ¬ y < c from fun hy => hx (hxy.trans hy))]
      exact (hf a).2.1 x y (not_lt.1 hx) hxy
  have hp : GrowthProfile (cutId c f) := growth_of_eventual fun a =>
    ⟨hm a, f a, (hf a).1, eventually_atTop.2 ⟨c, fun n hn => (if_neg (not_lt.2 hn)).symm⟩⟩
  refine ⟨_, hp, ?_, ?_⟩
  · intro ρ hρ B
    have hx : c ≤ max B c := le_max_right _ _
    refine ⟨max B c, le_max_left _ _, ?_⟩
    rw [(wval_cutId hc ρ.2 hx).2, (wval_cutId hc ρ.1 hx).2]
    exact hw ρ hρ _ hx
  · intro B
    have hx : c ≤ max B c := le_max_right _ _
    refine ⟨σ, hσ, max B c, le_max_left _ _, ?_⟩
    rw [(wval_cutId hc σ.2 hx).2, (wval_cutId hc σ.1 hx).2]
    exact hs _ hx

theorem cofinal_of_exp {rs : List (List ℕ × List ℕ)} (hne : rs ≠ []) (h : ExpOriented rs) :
    CofinalDrop rs :=
  cofinal_of_removal (expRemovesFrom_zero (expRemoves_of_exp hne h))

/-- On the doubled equations all the extra freedom gives exactly the same answers. -/
theorem tieRules_cofinal_iff {E : List Eqn} (he : Pure E) (hp : HasSucc E) :
    CofinalDrop (tieRules E) ↔ PosSolved E := by
  constructor
  · rintro ⟨f, hf, hc⟩
    exact (posSolved_of_cofinal he hp hf hc).2
  · intro h
    exact cofinal_of_exp (List.cons_ne_nil _ _) ((tieRules_exp_iff he hp).1.mpr h)

/-- On the exact output of the reduction the two tests are equivalent. -/
theorem tie_cofinal_iff (E : Eqs) : CofinalDrop (tieSys E) ↔ NatPolyOriented (tieSys E) :=
  (tieRules_cofinal_iff (toE_pure E) (toE_plus E)).trans
    (solves_toE.trans (tie_exp_iff E).1.symm)

/-- For a single rule even this relaxed test still has the same Boolean decision. -/
theorem decide_one_cofinal (ρ : List ℕ × List ℕ) : decideExp ρ = true ↔ CofinalDrop [ρ] := by
  rw [decide_oneExp]
  refine ⟨cofinal_of_exp (List.cons_ne_nil _ _), ?_⟩
  rintro ⟨f, hf, _, hs⟩
  have h : ∃ᶠ n in atTop, wval f ρ.2 n < wval f ρ.1 n := by
    apply frequently_atTop.2
    intro B
    obtain ⟨σ, hσ, n, hn, hlt⟩ := hs B
    rw [List.mem_singleton.1 hσ] at hlt
    exact ⟨n, hn, hlt⟩
  exact (oneExp_iff ρ).mpr ((hit_of_cofinal (u := ρ.1) (v := ρ.2)
    (fun a => ⟨(hf a).1, (hf a).2.1⟩) (fun a => (hf a).2.2) h).imp id expPlace_of_hit)

end ObservationBoundary.Meta.MatrixTermination
