/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelHierarchy

set_option autoImplicit false

/-! # A three state example with a shorter exponent -/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

open Matrix

def shortBound (n : ℕ) : List ℕ × List ℕ :=
  (2 :: List.replicate n 0, 2 :: (pumps 1 ++ [2]))

def shortCommon : List (List ℕ × List ℕ) :=
  ([0], []) :: ([0,1], [1,0,0]) :: ([0,0,2], [2,0]) :: gadS 1 0

def shortSystem (n : ℕ) := shortBound n :: shortCommon

theorem short_mem (r : List ℕ × List ℕ) : r ∈ stS 1 ↔ r ∈ shortSystem 32 := by
  have h : stS 1 = [([0], []), ([0,1], [1,0,0]), ([0,0,2], [2,0]), shortBound 32] ++ gadS 1 0 :=
    by decide
  rw [h]
  simp only [shortSystem, shortCommon, List.mem_append, List.mem_cons, List.not_mem_nil]
  tauto

/-- Lengthening the block of zeros preserves every strict comparison already present. -/
theorem short_lower {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CanonicallyOrderedAdd R] [Archimedean R] {e n : ℕ} (hn : n ≤ 32)
    {A : ℕ → Matrix (Fin e) (Fin e) R} {i f : Fin e}
    (hi : ∀ a, 1 ≤ A a i i) (hf : ∀ a, 1 ≤ A a f f)
    (hw : ∀ r ∈ shortSystem n, EntryLe (matW A r.2) (matW A r.1))
    (hs : ∃ r ∈ shortSystem n, matW A r.2 i f < matW A r.1 i f) : 3 ≤ e := by
  have h0 : EntryLe 1 (A 0) := by
    have h := hw ([0], []) (by simp [shortSystem, shortCommon])
    simpa only [matW_single, matW_nil] using h
  have hle : EntryLe (matW A (shortBound n).1) (matW A (shortBound 32).1) := by
    simp only [shortBound, matW_cons, matW_replicate]
    refine EntryLe.mul (EntryLe.refl _) ?_
    have h : EntryLe 1 (A 0 ^ (32 - n)) := by
      simpa only [one_pow] using EntryLe.pow h0 (32 - n)
    have k : EntryLe (A 0 ^ n) (A 0 ^ n * A 0 ^ (32 - n)) := entryLe_mul_one_le h
    rwa [← pow_add, Nat.add_sub_of_le hn] at k
  apply stS_states (D := 1) hi hf
  · intro r hr
    rcases List.mem_cons.mp ((short_mem r).mp hr) with rfl | h
    · exact (hw (shortBound n) List.mem_cons_self).trans hle
    · exact hw _ (List.mem_cons_of_mem _ h)
  · obtain ⟨r, hr, h⟩ := hs
    rcases List.mem_cons.mp hr with rfl | h'
    · exact ⟨shortBound 32, (short_mem _).mpr List.mem_cons_self, h.trans_le (hle i f)⟩
    · exact ⟨r, (short_mem r).mpr (List.mem_cons_of_mem _ h'), h⟩

def shortMatrix : ℕ → Matrix (Fin 3) (Fin 3) ℕ
  | 0 => !![1,0,3; 0,1,0; 0,0,1]
  | 1 => !![1,0,0; 0,1,0; 0,0,3]
  | 2 => !![1,0,0; 0,0,0; 0,0,1]
  | 5 => !![1,1,1; 0,1,0; 0,0,1]
  | 6 => !![1,0,1; 0,2,5; 0,0,1]
  | _ => 1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem short_witness : Compatible shortMatrix 0 2 (shortSystem 7) := by
  have hall : ∀ r ∈ shortSystem 7,
      (∀ i j, matW shortMatrix r.2 i j ≤ matW shortMatrix r.1 i j) ∧
        matW shortMatrix r.2 0 2 < matW shortMatrix r.1 0 2 := by decide
  exact ⟨fun a => by unfold shortMatrix; split <;> decide,
    fun a => by unfold shortMatrix; split <;> decide,
    fun r h => (hall r h).1, fun r h => (hall r h).2⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem short_tie :
    matW shortMatrix (shortBound 6).1 0 2 = 18 ∧ matW shortMatrix (shortBound 6).2 0 2 = 18 := by
  decide

theorem example_three :
    (shortSystem 7).Nodup ∧ (shortSystem 7).length = 8 ∧ Step ℕ 3 (shortSystem 7) [] ∧
    ∀ (R : Type) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
      [CanonicallyOrderedAdd R] [Archimedean R] (d : ℕ), d < 3 → ∀ t, ¬ Steps R d t (shortSystem 7) [] := by
  refine ⟨by decide, by decide, step_nil_iff.mpr ⟨shortMatrix, 0, 2, short_witness⟩, ?_⟩
  intro R _ _ _ _ _ d hd t h
  obtain ⟨A, i, f, hi, hf, hw, hs⟩ := h.first (B := shortSystem 7) (by decide) (List.Subset.refl _)
  exact (not_le.mpr hd) (short_lower (by decide : 7 ≤ 32) hi hf hw hs)

end ObservationBoundary.Meta.MatrixTermination.Levels
