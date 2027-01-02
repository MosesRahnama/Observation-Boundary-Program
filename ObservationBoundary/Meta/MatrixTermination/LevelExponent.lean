/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelExponentModel
import ObservationBoundary.Meta.MatrixTermination.LevelExample

set_option autoImplicit false

/-! # The least exponent at the minimum number of states -/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

open Matrix

/-- The feasible natural values of the distinguished entry of the slack letter. -/
theorem weight_iff {D N t : ℕ} :
    (∃ (A : ℕ → Matrix (Fin (D+2)) (Fin (D+2)) ℕ) (i f : Fin (D+2)),
      A 0 i f = t ∧ Compatible A i f (stSAt D N)) ↔
    0 < t ∧ (0 < D → 3 ≤ t) ∧ D * pumpCost D t < N * t := by
  constructor
  · rintro ⟨A, i, f, rfl, h⟩
    exact weight_lower le_rfl h
  · rintro ⟨ht, hD, hN⟩
    obtain ⟨A,i,f,_,he,h⟩ := weighted_model ht hD hN
    exact ⟨A,i,f,he,h⟩

/-- A positive excess of one in the exponent suffices with natural weights. -/
theorem exponent_suffices {D N : ℕ} (h : growthCost D < N) :
    ∃ (A : ℕ → Matrix (Fin (D+2)) (Fin (D+2)) ℕ) (i f : Fin (D+2)),
      i ≠ f ∧ Compatible A i f (stSAt D N) := by
  let t := 3 + D * unitCost D
  have fit : D * pumpCost D t < N * t := by
    rw [pumpCost, Nat.mul_add, ← Nat.mul_assoc]
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right t (Nat.succ_le_of_lt h))
    rw [Nat.succ_mul]
    change growthCost D * t + D * unitCost D < growthCost D * t + t
    unfold t
    omega
  obtain ⟨A,i,f,hne,_,ha⟩ := weighted_model (by unfold t; omega) (fun _ => by unfold t; omega) fit
  exact ⟨A,i,f,hne,ha⟩

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [CanonicallyOrderedAdd R] [Archimedean R] {D N d s : ℕ}

/-- Any number of steps still requires the D+2 states, for every exponent. -/
theorem exponent_states (h : Steps R d s (stSAt D N) []) : D+2 ≤ d := by
  obtain ⟨A,i,f,hi,hf,hw,hs⟩ := h.first (B := stSAt D N) (by simp [stSAt]) (List.Subset.refl _)
  exact stSAt_states hi hf hw hs

/-- At the least possible state count the exponent condition does not depend on the domain. -/
theorem exponent_iff : Step R (D+2) (stSAt D N) [] ↔ growthCost D < N := by
  constructor
  · intro h
    obtain ⟨A,i,f,hA⟩ := step_nil_iff.mp h
    exact exponent_lower le_rfl hA
  · intro h
    obtain ⟨A,i,f,_,hA⟩ := exponent_suffices h
    exact Step.cast (step_nil_iff.mpr ⟨A,i,f,hA⟩)

theorem shortSystem_mem {r : List ℕ × List ℕ} : r ∈ shortSystem N ↔ r ∈ stSAt 1 N := by
  have he : stSAt 1 N =
      ([0],[]) :: ([0,1],[1,0,0]) :: ([0,0,2],[2,0]) :: shortBound N :: gadS 1 0 := rfl
  rw [he]
  simp only [shortSystem,shortCommon,List.mem_cons]
  tauto

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
theorem short_compatible_iff {A : ℕ → Matrix (Fin d) (Fin d) R} {i f : Fin d} :
    Compatible A i f (shortSystem N) ↔ Compatible A i f (stSAt 1 N) :=
  ⟨fun h => ⟨h.initial,h.final,fun r hr => h.weak r (shortSystem_mem.mpr hr),
    fun r hr => h.strict r (shortSystem_mem.mpr hr)⟩,
   fun h => ⟨h.initial,h.final,fun r hr => h.weak r (shortSystem_mem.mp hr),
    fun r hr => h.strict r (shortSystem_mem.mp hr)⟩⟩

theorem short_states (h : Steps R d s (shortSystem N) []) : 3 ≤ d := by
  obtain ⟨A,i,f,hi,hf,hw,hs⟩ := h.first (B := shortSystem N) (by simp [shortSystem]) (List.Subset.refl _)
  obtain ⟨r,hr,ht⟩ := hs
  exact stSAt_states (D := 1) (N := N) hi hf (fun r hr => hw r (shortSystem_mem.mpr hr))
    ⟨r,shortSystem_mem.mp hr,ht⟩

theorem short_exponent_iff : Step R 3 (shortSystem N) [] ↔ 4 ≤ N := by
  have he : Step R 3 (shortSystem N) [] ↔ Step R (1+2) (stSAt 1 N) [] := by
    rw [step_nil_iff,step_nil_iff]
    exact exists_congr (fun _ => exists_congr (fun _ => exists_congr (fun _ => short_compatible_iff)))
  rw [he,exponent_iff]
  change 3 < N ↔ 4 ≤ N
  omega

theorem short_weight_iff {t : ℕ} :
    (∃ (A : ℕ → Matrix (Fin 3) (Fin 3) ℕ) (i f : Fin 3),
      A 0 i f = t ∧ Compatible A i f (shortSystem N)) ↔ 3 ≤ t ∧ 3*t+9 < N*t := by
  simp only [short_compatible_iff]
  rw [weight_iff (D := 1)]
  simp only [pumpCost,unitCost]
  norm_num
  omega

end ObservationBoundary.Meta.MatrixTermination.Levels
