/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelHierarchy
import ObservationBoundary.Meta.MatrixTermination.CoefficientDomain
import Mathlib.Data.Real.Irrational

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Each number of states and each number of proof steps is needed

The module `LevelStates` proves that an automaton that is compatible with the system `stS D` and strict for one of its
rules has at least `D + 2` states, for all weights, and the module `LevelModels` gives an automaton with `D + 2` states and
natural weights that is strict for all rules.

For letters `x_0, x_1, ...` the rule `upR j` is `x_j x_(j+1) → x_(j+1) x_j x_j`, and the rule `dnR j` is `x_(j+1) → x_j`. An
automaton that is weakly compatible with `dnR j`, `upR j` and `upR (j + 1)` is not strict for `upR j`
(`upR_not_strict`), and its matrix of `x_j` has the entry of the identity matrix at the two end states (`letter_entry`). So
a proof removes the rules `upR j` one after the other, and each of them needs a step of its own (`tower_steps`).

Together both systems show that each level `M(ℕ, d) ^ s` with `d ≥ 2` and `s ≥ 1` contains a system without a proof with fewer
states and without a proof with fewer steps, over all weights (`exists_level_steps`). The inclusions between the levels
follow (`steps_subset_iff`).

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

open Matrix Automaton

/-! ## A system for each number of steps -/

/-- The rule `x_(j+1) → x_j`. The letter `x_j` has the number `N + j`. -/
def dnR (N j : ℕ) : List ℕ × List ℕ := ([N + (j + 1)], [N + j])

/-- The rule `x_j x_(j+1) → x_(j+1) x_j x_j`. -/
def upR (N j : ℕ) : List ℕ × List ℕ := ([N + j, N + (j + 1)], [N + (j + 1), N + j, N + j])

/-- The first `k` rules `upR` and the first `k - 1` rules `dnR`. -/
def tower (N k : ℕ) : List (List ℕ × List ℕ) := (List.range k).map (upR N) ++ (List.range (k - 1)).map (dnR N)

theorem upR_mem {N k j : ℕ} (h : j < k) : upR N j ∈ tower N k :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 h))

theorem dnR_mem {N k j : ℕ} (h : j + 1 < k) : dnR N j ∈ tower N k :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 (by omega)))

theorem mem_tower {N k : ℕ} {ρ : List ℕ × List ℕ} (h : ρ ∈ tower N k) :
    (∃ j < k, ρ = upR N j) ∨ ∃ j, j + 1 < k ∧ ρ = dnR N j := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
    exact Or.inl ⟨j, List.mem_range.1 hj, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
    have := List.mem_range.1 hj
    exact Or.inr ⟨j, by omega, rfl⟩

theorem tower_mono {N k k' : ℕ} (h : k ≤ k') : tower N k ⊆ tower N k' := by
  intro ρ hρ
  rcases mem_tower hρ with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact upR_mem (by omega)
  · exact dnR_mem (by omega)

/-! ## The lower bound for the number of steps -/

section Lower

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] {d : ℕ}

/-- A strict entry gives a positive summand. -/
theorem strict_corner {U V : Matrix (Fin d) (Fin d) R} {i f : Fin d} (h : EntryLe U V) (hs : U i f < V i f) :
    ∃ α : R, 0 < α ∧ EntryLe (U + cornerE α i f) V := by
  obtain ⟨α, hα⟩ := exists_add_of_le hs.le
  refine ⟨α, pos_iff_ne_zero.2 fun h0 => ?_, fun a b => ?_⟩
  · rw [hα, h0, add_zero] at hs
    exact lt_irrefl _ hs
  · rw [Matrix.add_apply]
    by_cases hab : a = i ∧ b = f
    · obtain ⟨rfl, rfl⟩ := hab
      rw [cornerE_same, hα]
    · have e : cornerE α i f a b = 0 := by simp [cornerE, hab]
      rw [e, add_zero]
      exact h a b

variable [Archimedean R] {A : ℕ → Matrix (Fin d) (Fin d) R} {i f : Fin d} {N j : ℕ}

/-- Under the rules `dnR j` and `upR (j + 1)` no loop above one of `x_(j+1)` is reached from `i` through `x_j`. -/
theorem no_large_loop (hi : ∀ a, 1 ≤ A a i i) (h1 : EntryLe (matW A (dnR N j).2) (matW A (dnR N j).1))
    (h3 : EntryLe (matW A (upR N (j + 1)).2) (matW A (upR N (j + 1)).1)) :
    ¬ ∃ q, (∃ n < d, 0 < (A (N + j) * A (N + (j + 1)) ^ n) i q) ∧ ∃ p, 1 < (A (N + (j + 1)) ^ p) q q := by
  rintro ⟨q, ⟨n, _, hn⟩, p, hp⟩
  simp only [dnR, upR, matW_cons, matW_nil, mul_one] at h1 h3
  have hn' : 0 < (A (N + (j + 1)) ^ (n + 1)) i q := hn.trans_le (by
    rw [pow_succ']
    exact EntryLe.mul h1 (EntryLe.refl _) i q)
  have h4 : EntryLe (A (N + (j + 1 + 1)) * (A (N + (j + 1)) * A (N + (j + 1)) * (A (N + (j + 1)) * A (N + (j + 1)))))
      (A (N + (j + 1)) * A (N + (j + 1)) * A (N + (j + 1 + 1))) := by
    rw [← mul_assoc (A (N + (j + 1 + 1))), mul_assoc (A (N + (j + 1))) (A (N + (j + 1))) (A (N + (j + 1 + 1)))]
    refine (EntryLe.mul h3 (EntryLe.refl _)).trans ?_
    rw [mul_assoc]
    exact EntryLe.mul (EntryLe.refl _) h3
  have slow : Slow fun n => rowS ((A (N + (j + 1)) * A (N + (j + 1))) ^ n) i :=
    row_slow ((one_le_mul (hi _) (hi _)).trans (mul_le_mul_entry _ _ i i i)) (hi _) h4
  refine absurd (prefix_loops (U := A (N + (j + 1)) ^ (n + 1)) (Y := A (N + (j + 1))) slow ?_ hn' p) (not_le.2 hp)
  have e : A (N + (j + 1)) ^ (n + 1) * (A (N + (j + 1)) * A (N + (j + 1))) =
      A (N + (j + 1)) * A (N + (j + 1)) * A (N + (j + 1)) ^ (n + 1) :=
    ((Commute.refl _).pow_left (n + 1)).mul_right ((Commute.refl _).pow_left (n + 1))
  rw [e]
  exact EntryLe.refl _

/-- As long as `dnR j` and `upR (j + 1)` are present, no automaton is strict for `upR j`. -/
theorem upR_not_strict (hi : ∀ a, 1 ≤ A a i i) (hf : ∀ a, 1 ≤ A a f f)
    (h1 : EntryLe (matW A (dnR N j).2) (matW A (dnR N j).1))
    (h2 : EntryLe (matW A (upR N j).2) (matW A (upR N j).1))
    (h3 : EntryLe (matW A (upR N (j + 1)).2) (matW A (upR N (j + 1)).1)) :
    ¬ matW A (upR N j).2 i f < matW A (upR N j).1 i f := by
  intro hs
  obtain ⟨α, hα0, hα⟩ := strict_corner h2 hs
  refine no_large_loop hi h1 h3 ?_
  simp only [upR, matW_cons, matW_nil, mul_one] at hα
  exact exists_large_loop hα0 (hi _) (hf _) (hi _) (hf _) hα

/-- Under the same rules the matrix of `x_j` has the entry of the identity matrix at `(i, f)`. -/
theorem letter_entry (hi : ∀ a, 1 ≤ A a i i) (hf : ∀ a, 1 ≤ A a f f)
    (h1 : EntryLe (matW A (dnR N j).2) (matW A (dnR N j).1))
    (h2 : EntryLe (matW A (upR N j).2) (matW A (upR N j).1))
    (h3 : EntryLe (matW A (upR N (j + 1)).2) (matW A (upR N (j + 1)).1)) :
    A (N + j) i f = (1 : Matrix (Fin d) (Fin d) R) i f := by
  have h2' := h2
  simp only [upR, matW_cons, matW_nil, mul_one] at h2'
  rcases eq_or_ne i f with rfl | hne
  · rw [Matrix.one_apply_eq]
    have := (row_slow (hi _) (hi _) h2').loop_le 1
    rw [pow_one] at this
    exact le_antisymm this (hi _)
  · rw [Matrix.one_apply_ne hne]
    by_contra h0
    exact no_large_loop hi h1 h3 (exists_large_loop_entry hne (hi _) (hf _) (hi _) (pos_iff_ne_zero.2 h0) h2')

/-- As long as `dnR (j + 1)`, `upR (j + 1)` and `upR (j + 2)` are present, no automaton is strict for `dnR j`. -/
theorem dnR_not_strict (hi : ∀ a, 1 ≤ A a i i) (hf : ∀ a, 1 ≤ A a f f)
    (h1 : EntryLe (matW A (dnR N (j + 1)).2) (matW A (dnR N (j + 1)).1))
    (h2 : EntryLe (matW A (upR N (j + 1)).2) (matW A (upR N (j + 1)).1))
    (h3 : EntryLe (matW A (upR N (j + 1 + 1)).2) (matW A (upR N (j + 1 + 1)).1)) :
    ¬ matW A (dnR N j).2 i f < matW A (dnR N j).1 i f := by
  simp only [dnR, matW_cons, matW_nil, mul_one]
  rw [letter_entry hi hf h1 h2 h3, not_lt]
  rcases eq_or_ne i f with rfl | hne
  · rw [Matrix.one_apply_eq]
    exact hi _
  · rw [Matrix.one_apply_ne hne]
    exact zero_le _

/-- **The number of steps.** A proof for a system that contains the tower with `k` rules `upR` has at least `k` steps. -/
theorem tower_steps {N e : ℕ} : ∀ {t k : ℕ} {X : List (List ℕ × List ℕ)}, Steps R e t X [] → tower N k ⊆ X → k ≤ t
  | 0, k, X, h, hX => by
    by_contra hk
    exact List.not_mem_nil (h.1 (hX (upR_mem (N := N) (j := 0) (by omega))))
  | t + 1, k, X, ⟨Z, h1, h2⟩, hX => by
    have hZ : tower N (k - 1) ⊆ Z := by
      intro ρ hρ
      by_contra hn
      obtain ⟨_, A, i, f, hi, hf, hw, hs⟩ := h1
      rcases mem_tower hρ with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact upR_not_strict hi hf (hw _ (hX (dnR_mem (by omega)))) (hw _ (hX (upR_mem (by omega))))
          (hw _ (hX (upR_mem (by omega)))) (hs _ (hX (upR_mem (by omega))) hn)
      · exact dnR_not_strict hi hf (hw _ (hX (dnR_mem (by omega)))) (hw _ (hX (upR_mem (by omega))))
          (hw _ (hX (upR_mem (by omega)))) (hs _ (hX (dnR_mem (by omega))) hn)
    have := tower_steps h2 hZ
    omega

end Lower

/-! ## The automata for the tower -/

section Upper

variable {d : ℕ}

/-- The matrix `I + E` for the matrix `E` with the entry one at `(i, f)`. -/
def tM (i f : Fin d) : Matrix (Fin d) (Fin d) ℕ := 1 + Matrix.single i f 1

/-- The matrix `I + E + 2 F` for the matrix `F` with the entry one at `(f, f)`. -/
def gM (i f : Fin d) : Matrix (Fin d) (Fin d) ℕ := 1 + Matrix.single i f 1 + (Matrix.single f f 1 + Matrix.single f f 1)

/-- The matrices of the letters `x_j` in the step that removes the rule `upR k`. -/
def twM (i f : Fin d) (k j : ℕ) : Matrix (Fin d) (Fin d) ℕ := if j < k then 1 else if j = k then tM i f else gM i f

/-- The letters below `N` have the matrices `P`, and the letters `x_j` have the matrices `twM`. -/
def joM (P : ℕ → Matrix (Fin d) (Fin d) ℕ) (i f : Fin d) (N k y : ℕ) : Matrix (Fin d) (Fin d) ℕ :=
  if y < N then P y else twM i f k (y - N)

variable {i f : Fin d}

theorem tM_gM (h : i ≠ f) : tM i f * gM i f = gM i f * (tM i f * tM i f) + Matrix.single i f 1 := by
  have h1 : Matrix.single i f (1 : ℕ) * Matrix.single i f 1 = 0 := Matrix.single_mul_single_of_ne _ _ _ _ h.symm _
  have h2 : Matrix.single f f (1 : ℕ) * Matrix.single i f 1 = 0 := Matrix.single_mul_single_of_ne _ _ _ _ h.symm _
  have h3 : Matrix.single i f (1 : ℕ) * Matrix.single f f 1 = Matrix.single i f 1 := by
    rw [Matrix.single_mul_single_same, one_mul]
  unfold tM gM
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h1, h2, h3, add_zero]
  abel

theorem one_le_tM : EntryLe 1 (tM i f) := fun _ _ => Nat.le_add_right _ _

theorem tM_le_gM : EntryLe (tM i f) (gM i f) := fun _ _ => Nat.le_add_right _ _

theorem twM_loop (k j : ℕ) (a : Fin d) : 1 ≤ twM i f k j a a := by
  have h0 : 1 ≤ (1 : Matrix (Fin d) (Fin d) ℕ) a a := (Matrix.one_apply_eq a).ge
  unfold twM
  split_ifs
  · exact h0
  · exact h0.trans (one_le_tM a a)
  · exact h0.trans ((one_le_tM a a).trans (tM_le_gM a a))

theorem twM_mono (k j : ℕ) : EntryLe (twM i f k j) (twM i f k (j + 1)) := by
  unfold twM
  split_ifs <;> first
    | exact EntryLe.refl _
    | exact one_le_tM
    | exact tM_le_gM
    | exact one_le_tM.trans tM_le_gM
    | omega

theorem matW_low {P : ℕ → Matrix (Fin d) (Fin d) ℕ} {N k : ℕ} {w : List ℕ} (h : ∀ a ∈ w, a < N) :
    matW (joM P i f N k) w = matW P w := by
  unfold matW
  exact congrArg List.prod (List.map_congr_left fun a ha => if_pos (h a ha))

theorem joM_high {P : ℕ → Matrix (Fin d) (Fin d) ℕ} (N k j : ℕ) : joM P i f N k (N + j) = twM i f k j := by
  unfold joM
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- An automaton for other letters with different end states also makes one step for the tower. -/
theorem tower_step {N k : ℕ} {X Y : List (List ℕ × List ℕ)} (h0 : Y ⊆ X) {P : ℕ → Matrix (Fin d) (Fin d) ℕ}
    (hne : i ≠ f) (hi : ∀ a, 1 ≤ P a i i) (hf : ∀ a, 1 ≤ P a f f)
    (hw : ∀ ρ ∈ X, EntryLe (matW P ρ.2) (matW P ρ.1)) (hs : ∀ ρ ∈ X, ρ ∉ Y → matW P ρ.2 i f < matW P ρ.1 i f)
    (hN : ∀ ρ ∈ X, ∀ a ∈ ρ.1 ++ ρ.2, a < N) : Step ℕ d (X ++ tower N (k + 1)) (Y ++ tower N k) := by
  have hl : ∀ ρ ∈ X, matW (joM P i f N k) ρ.1 = matW P ρ.1 ∧ matW (joM P i f N k) ρ.2 = matW P ρ.2 := fun ρ hρ =>
    ⟨matW_low fun a ha => hN ρ hρ a (List.mem_append_left _ ha),
      matW_low fun a ha => hN ρ hρ a (List.mem_append_right _ ha)⟩
  have e1 : ∀ j, j < k → twM i f k j = 1 := fun j h => if_pos h
  have e2 : twM i f k k = tM i f := by rw [twM, if_neg (lt_irrefl _), if_pos rfl]
  have e3 : twM i f k (k + 1) = gM i f := by rw [twM, if_neg (by omega), if_neg (by omega)]
  have hup : ∀ j ≤ k, EntryLe (matW (joM P i f N k) (upR N j).2) (matW (joM P i f N k) (upR N j).1) ∧
      (j = k → matW (joM P i f N k) (upR N j).2 i f < matW (joM P i f N k) (upR N j).1 i f) := by
    intro j hj
    simp only [upR, matW_cons, matW_nil, mul_one, joM_high]
    rcases Nat.lt_or_ge j k with h | h
    · refine ⟨?_, fun h' => absurd h' h.ne⟩
      rw [e1 j h, mul_one, mul_one, one_mul]
      exact EntryLe.refl _
    · obtain rfl : j = k := le_antisymm hj h
      rw [e2, e3, tM_gM hne]
      refine ⟨fun a b => Nat.le_add_right _ _, fun _ => ?_⟩
      rw [Matrix.add_apply, Matrix.single_apply_same]
      exact Nat.lt_succ_self _
  refine ⟨?_, joM P i f N k, i, f, fun a => ?_, fun a => ?_, fun ρ hρ => ?_, fun ρ hρ hY => ?_⟩
  · intro ρ hρ
    rcases List.mem_append.1 hρ with hρ | hρ
    · exact List.mem_append_left _ (h0 hρ)
    · exact List.mem_append_right _ (tower_mono (Nat.le_succ k) hρ)
  · unfold joM
    split_ifs
    · exact hi a
    · exact twM_loop _ _ _
  · unfold joM
    split_ifs
    · exact hf a
    · exact twM_loop _ _ _
  · rcases List.mem_append.1 hρ with hρ | hρ
    · rw [(hl ρ hρ).1, (hl ρ hρ).2]
      exact hw ρ hρ
    rcases mem_tower hρ with ⟨j, hj, rfl⟩ | ⟨j, _, rfl⟩
    · exact (hup j (Nat.lt_succ_iff.1 hj)).1
    · simp only [dnR, matW_cons, matW_nil, mul_one, joM_high]
      exact twM_mono k j
  · rcases List.mem_append.1 hρ with hρ | hρ
    · rw [(hl ρ hρ).1, (hl ρ hρ).2]
      exact hs ρ hρ fun h => hY (List.mem_append_left _ h)
    rcases mem_tower hρ with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · have hj := Nat.lt_succ_iff.1 hj
      exact (hup j hj).2 (le_antisymm hj (not_lt.1 fun h => hY (List.mem_append_right _ (upR_mem h))))
    · obtain rfl : k = j + 1 := by
        by_contra h
        exact hY (List.mem_append_right _ (dnR_mem (by omega)))
      simp only [dnR, matW_cons, matW_nil, mul_one, joM_high]
      rw [e1 j (Nat.lt_succ_self j), e2, Matrix.one_apply_ne hne, tM, Matrix.add_apply, Matrix.one_apply_ne hne,
        Matrix.single_apply_same]
      exact Nat.zero_lt_one

/-- The tower alone has a proof with one step for each rule `upR`. -/
theorem tower_chain {N : ℕ} (hne : i ≠ f) : ∀ k, Steps ℕ d k (tower N k) []
  | 0 => ⟨List.Subset.refl _, List.Subset.refl _⟩
  | k + 1 => ⟨tower N k, tower_step (X := []) (Y := []) (P := fun _ => 1) (List.Subset.refl _) hne
      (fun _ => (Matrix.one_apply_eq i).ge) (fun _ => (Matrix.one_apply_eq f).ge) (fun _ h => absurd h List.not_mem_nil)
      (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil), tower_chain hne k⟩

end Upper

/-! ## Inhabited levels -/

/-- The number of rules of the system `stS D`. -/
theorem stS_length (D : ℕ) : (stS D).length = 4 * D + 4 := by
  have h : ∀ l : List ℕ, (l.flatMap (gadS D)).length = 4 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      show 4 + 4 * l.length = _
      omega
  unfold stS
  simp only [List.length_cons, h, List.length_range]

theorem tower_length (N k : ℕ) : (tower N k).length = k + (k - 1) := by simp [tower]

/-! ## The rules are different -/

/-- A number that names the gadget of a rule: the last letter of the right side, or the letter that the rule erases. -/
def tagS (ρ : List ℕ × List ℕ) : ℕ := if ρ.2 = [] then ρ.1.headD 0 else ρ.2.getLastD 0

/-- The number of a rule of the gadget `j` is one of the letters `a_j` and `v_j`. -/
theorem tagS_gad {D j : ℕ} {ρ : List ℕ × List ℕ} (h : ρ ∈ gadS D j) : tagS ρ = aS j ∨ tagS ρ = vS j := by
  simp only [gadS, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [tagS]

/-- The four rules of a gadget are different. -/
theorem gadS_nodup (D j : ℕ) : (gadS D j).Nodup := by
  simp [gadS, fence, aS, vS]

/-- The rules of `stS D` are all different. -/
theorem stS_nodup (D : ℕ) : (stS D).Nodup := by
  have hg : ((List.range D).flatMap (gadS D)).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun j _ => gadS_nodup D j, List.nodup_range.imp fun {i j} hij => ?_⟩
    intro ρ hi hj
    have h1 := tagS_gad hi
    have h2 := tagS_gad hj
    simp only [aS, vS] at h1 h2
    omega
  have hn : ∀ ρ ∈ (List.range D).flatMap (gadS D), 5 ≤ tagS ρ := by
    intro ρ h
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
    have := tagS_gad hj
    simp only [aS, vS] at this
    omega
  have hb : tagS (2 :: List.replicate (budget D) 0, 2 :: (pumps D ++ [2])) = 2 := by
    rw [tagS, if_neg (List.cons_ne_nil _ _)]
    change ((2 :: pumps D) ++ [2]).getLastD 0 = 2
    rw [List.getLastD_eq_getLast?, List.getLast?_append]
    rfl
  refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨fun h => ?_,
    List.nodup_cons.2 ⟨fun h => ?_, hg⟩⟩⟩⟩
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with h | h | h | h
    · simp at h
    · simp at h
    · simp at h
    · exact absurd (hn _ h) (by decide)
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with h | h | h
    · simp at h
    · simp at h
    · exact absurd (hn _ h) (by decide)
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with h | h
    · simp at h
    · exact absurd (hn _ h) (by decide)
  · have := hn _ h
    omega

/-- The rules of `tower N k` are all different. -/
theorem tower_nodup (N k : ℕ) : (tower N k).Nodup := by
  refine List.nodup_append.2 ⟨List.nodup_range.map fun i j h => ?_, List.nodup_range.map fun i j h => ?_, ?_⟩
  · simp only [upR, Prod.mk.injEq, List.cons.injEq] at h
    omega
  · simp only [dnR, Prod.mk.injEq, List.cons.injEq] at h
    omega
  · intro ρ h1 σ h2 h
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 h2
    simp [upR, dnR] at h

/-- The rules of both systems are all different if the letters of `stS D` have numbers below `N`. -/
theorem stS_tower_nodup {D N k : ℕ} (hN : ∀ ρ ∈ stS D, ∀ a ∈ ρ.1 ++ ρ.2, a < N) : (stS D ++ tower N k).Nodup := by
  refine List.nodup_append.2 ⟨stS_nodup D, tower_nodup N k, fun ρ h1 σ h2 h => ?_⟩
  subst h
  rcases mem_tower h2 with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
  · have := hN _ h1 (N + j) (by simp [upR])
    omega
  · have := hN _ h1 (N + j) (by simp [dnR])
    omega

/-! ## Each level is inhabited -/

/-- **Each level is inhabited.** For `d ≥ 2` and `s ≥ 1` some system with `4 d + 2 s - 5` different rules has a termination
proof with `d` states, `s` steps and natural weights. It has no proof with fewer states and any number of steps, and no proof
with fewer steps and any number of states, for all weights `R`. -/
theorem exists_level_steps {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) : ∃ X : List (List ℕ × List ℕ),
    X.Nodup ∧ X.length + 5 = 4 * d + 2 * s ∧ Steps ℕ d s X [] ∧
    ∀ (R : Type) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R],
      (∀ d' < d, ∀ t, ¬ Steps R d' t X []) ∧ ∀ e, ∀ t < s, ¬ Steps R e t X [] := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨A, i, f, hne, hi, hf, hw⟩ := stS_model D
  obtain ⟨N, hN⟩ : ∃ N, ∀ ρ ∈ stS D, ∀ a ∈ ρ.1 ++ ρ.2, a < N := by
    refine ⟨((stS D).flatMap fun ρ => ρ.1 ++ ρ.2).toFinset.sup id + 1, fun ρ hρ a ha => Nat.lt_succ_of_le ?_⟩
    exact Finset.le_sup (f := id) (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨ρ, hρ, ha⟩))
  refine ⟨stS D ++ tower N (k + 1), stS_tower_nodup hN, ?_, ⟨tower N k, ?_, tower_chain hne k⟩, fun R => ?_⟩
  · rw [List.length_append, stS_length, tower_length]
    omega
  · exact tower_step (Y := []) (List.nil_subset _) hne hi hf (fun ρ hρ => (hw ρ hρ).1) (fun ρ hρ _ => (hw ρ hρ).2) hN
  · intro _ _ _ _ _
    refine ⟨fun d' hd' t h => ?_, fun e t ht h => ?_⟩
    · obtain ⟨B, a, b, h1, h2, h3, h4⟩ := h.first (B := stS D) (List.cons_ne_nil _ _) (List.subset_append_left _ _)
      have := stS_states h1 h2 h3 h4
      omega
    · have := tower_steps (R := R) h (List.subset_append_right (stS D) (tower N (k + 1)))
      omega

/-! ## Inclusions between the levels -/

section Inclusions

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

/-- New states with loops of weight one. -/
theorem Step.mono {d d' : ℕ} (hd : d ≤ d') {X Y : List (List ℕ × List ℕ)} (h : Step R d X Y) : Step R d' X Y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨h0, A, i, f, hi, hf, hw, hs⟩ := h
  let B : ℕ → Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) R := fun y => Matrix.fromBlocks (A y) 0 0 1
  let e : Fin (d + m) ≃ Fin d ⊕ Fin m := finSumFinEquiv.symm
  have hB : ∀ w, wm B w = Matrix.fromBlocks (matW A w) 0 0 1 := by
    intro w
    induction w with
    | nil => rw [wm_nil, matW_nil, Matrix.fromBlocks_one]
    | cons a w ih =>
      rw [wm_cons, ih, matW_cons, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
  have key : ∀ w, matW (fun y => (B y).submatrix e e) w = (wm B w).submatrix e e := fun w => wm_reindex e _ w
  refine ⟨h0, fun y => (B y).submatrix e e, e.symm (.inl i), e.symm (.inl f), fun a => ?_, fun a => ?_,
    fun ρ hρ a b => ?_, fun ρ hρ hY => ?_⟩
  · show 1 ≤ B a (e (e.symm (.inl i))) (e (e.symm (.inl i)))
    rw [Equiv.apply_symm_apply]
    exact hi a
  · show 1 ≤ B a (e (e.symm (.inl f))) (e (e.symm (.inl f)))
    rw [Equiv.apply_symm_apply]
    exact hf a
  · rw [key, key, hB, hB, Matrix.submatrix_apply, Matrix.submatrix_apply]
    rcases e a with a | a <;> rcases e b with b | b
    · exact hw ρ hρ a b
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  · rw [key, key, hB, hB, Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hs ρ hρ hY

theorem Steps.mono_states {d d' : ℕ} (hd : d ≤ d') : ∀ {s : ℕ} {X Y : List (List ℕ × List ℕ)}, Steps R d s X Y →
    Steps R d' s X Y
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨Z, h1, h2⟩ => ⟨Z, h1.mono hd, h2.mono_states hd⟩

/-- Two lists with the same rules. -/
theorem Step.of_same {d : ℕ} (hd : 1 ≤ d) {X Y : List (List ℕ × List ℕ)} (h1 : X ⊆ Y) (h2 : Y ⊆ X) : Step R d X Y := by
  obtain ⟨_, A, i, f, a, b, c, _⟩ := Step.refl (R := R) hd X
  exact ⟨h2, A, i, f, a, b, c, fun ρ hX hY => absurd (h1 hX) hY⟩

/-- A proof with more states and more steps. -/
theorem Steps.mono {d d' s s' : ℕ} (h1 : 1 ≤ d) (hd : d ≤ d') (hs : s ≤ s') {X Y : List (List ℕ × List ℕ)}
    (h : Steps R d s X Y) : Steps R d' s' X Y := by
  have key : ∀ {t : ℕ} {X Y : List (List ℕ × List ℕ)}, Steps R d t X Y → Steps R d (t + 1) X Y := by
    intro t
    induction t with
    | zero => exact fun h => ⟨_, Step.of_same h1 h.1 h.2, List.Subset.refl _, List.Subset.refl _⟩
    | succ t ih => exact fun ⟨Z, h2, h3⟩ => ⟨Z, h2, ih h3⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  have h2 : ∀ m, Steps R d (s + m) X Y := by
    intro m
    induction m with
    | zero => exact h
    | succ m ih => exact key ih
  exact (h2 m).mono_states hd

theorem Steps.cast {d : ℕ} : ∀ {s : ℕ} {X Y : List (List ℕ × List ℕ)}, Steps ℕ d s X Y → Steps R d s X Y
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨Z, h1, h2⟩ => ⟨Z, h1.cast, h2.cast⟩

end Inclusions

/-- With fewer states or fewer steps some system is missing, for all weights. -/
theorem steps_not_subset {d s d' s' : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) (h : ¬ (d ≤ d' ∧ s ≤ s')) :
    ∃ X : List (List ℕ × List ℕ), Steps ℕ d s X [] ∧
      ∀ (R : Type) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R],
        ¬ Steps R d' s' X [] := by
  obtain ⟨X, _, _, h1, h2⟩ := exists_level_steps hd hs
  refine ⟨X, h1, fun R => ?_⟩
  intro _ _ _ _ _ h3
  rcases Nat.lt_or_ge d' d with h4 | h4
  · exact (h2 R).1 d' h4 s' h3
  · exact (h2 R).2 d' s' (not_le.1 fun h5 => h ⟨h4, h5⟩) h3

/-- **The inclusions between the levels.** -/
theorem steps_subset_iff (R : Type) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
    [Archimedean R] {d s d' s' : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    (∀ X Y : List (List ℕ × List ℕ), Steps R d s X Y → Steps R d' s' X Y) ↔ d ≤ d' ∧ s ≤ s' := by
  refine ⟨fun h => ?_, fun h X Y h1 => h1.mono (by omega) h.1 h.2⟩
  by_contra hn
  obtain ⟨X, h1, h2⟩ := steps_not_subset hd hs hn
  exact h2 R (h X [] h1.cast)

/-! ## The weight domains -/

/-- For each `d ≥ 2` some system has a strictly compatible automaton with `d` states and rational weights, and no proof with
`d` states and natural weights for any number of steps. -/
theorem half_level {d : ℕ} (hd : 2 ≤ d) : ∃ X : List (List ℕ × List ℕ), Step ℚ≥0 d X [] ∧ ∀ s, ¬ Steps ℕ d s X [] := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h0 : Solvable ℚ≥0 (([[0], [0]], [[]]) : List (List ℕ) × List (List ℕ)) :=
    ⟨fun _ => 2⁻¹, by
      show value _ [[0], [0]] = value _ [[]]
      rw [show ([[0], [0]] : List (List ℕ)) = [[0]] ++ [[0]] from rfl, value_append, value_unknown, value_one, ← two_mul]
      exact mul_inv_cancel₀ two_ne_zero⟩
  refine ⟨sys D ([[0], [0]], [[]]), step_of_solvable h0, fun s hs => ?_⟩
  obtain ⟨m, hm⟩ := solvable_of_steps hs
  simp [value] at hm
  omega

/-- For each `d ≥ 2` and weights with a square root of two, some system has a strictly compatible automaton with `d` states,
and no proof with `d` states and rational weights for any number of steps. -/
theorem root_level {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
    {x : R} (hx : x * x = 1 + 1) {d : ℕ} (hd : 2 ≤ d) : ∃ X : List (List ℕ × List ℕ), Step R d X [] ∧
      ∀ s, ¬ Steps ℚ≥0 d s X [] := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h0 : Solvable R (([[0, 0]], [[], []]) : List (List ℕ) × List (List ℕ)) := ⟨fun _ => x, by
    show value _ (mulP [[0]] [[0]]) = value _ ([[]] ++ [[]])
    rw [value_mulP, value_append, value_unknown, value_one, hx]⟩
  refine ⟨sys D ([[0, 0]], [[], []]), step_of_solvable h0, fun s hs => ?_⟩
  obtain ⟨m, hm⟩ := solvable_of_steps hs
  have h2 : m 0 * m 0 = 2 := by
    simp [value] at hm
    rw [hm]
    norm_num
  have h3 : ((m 0 : ℚ) : ℝ) * ((m 0 : ℚ) : ℝ) = 2 := by exact_mod_cast h2
  refine irrational_sqrt_two ⟨(m 0 : ℚ), ?_⟩
  rw [← h3, Real.sqrt_mul_self (by exact_mod_cast (m 0).2)]

end ObservationBoundary.Meta.MatrixTermination.Levels
