/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.RunRemoval

set_option autoImplicit false

/-!
# Ranks of the cells of a run

The cells of `RunCells.lean` have ranks. A letter keeps a cell or leads to a cell of a higher rank. So the matrices of
the letters over the cells are upper triangular in the order of the ranks. The two sides of a weak rule both begin with
the start letter or both have no start letter. The separation of `RunRemoval.lean` holds with these two properties.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

/-! ## The start letter -/

/-- The start letter `2` is the first letter and occurs at no other place. -/
def Started (w : List ℕ) : Prop := ∃ v, w = 2 :: v ∧ ∀ x ∈ v, x ≠ 2

/-- Both sides have no start letter, or both sides begin with the start letter. -/
def Shape (τ : List ℕ × List ℕ) : Prop :=
  ((∀ x ∈ τ.1, x ≠ 2) ∧ ∀ x ∈ τ.2, x ≠ 2) ∨ (Started τ.1 ∧ Started τ.2)

theorem CellSys.Same.shape {S : CellSys} {u v : List ℕ} (h : S.Same u v) : Shape (u, v) := by
  have key : ∀ {u : List ℕ} {b : ℕ}, Ord u → (b = 5 ∨ b = 6) → ∀ x ∈ u ++ [b], x ≠ 2 := by
    intro u b hu hb x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact (hu x hx).1
    · rw [List.mem_singleton.1 hx]
      omega
  cases h with
  | ord hu hv _ _ _ => exact Or.inl ⟨fun x hx => (hu x hx).1, fun x hx => (hv x hx).1⟩
  | start hu hv _ => exact Or.inr ⟨⟨_, rfl, fun x hx => (hu x hx).1⟩, ⟨_, rfl, fun x hx => (hv x hx).1⟩⟩
  | last hu hv hb hb' _ => exact Or.inl ⟨key hu hb, key hv hb'⟩

/-! ## Ranks -/

/-- Different cells have different ranks, and each letter keeps a cell or leads to a cell of a higher rank. -/
def CellSys.Ranked (S : CellSys) : Prop :=
  ∃ r : S.C → ℕ, Function.Injective r ∧ ∀ s c d, S.mv s c = some d → d = c ∨ r c < r d

/-- The rank of a cell for a start word of length `k` and a run of `T` steps. -/
def cellRank (k T : ℕ) : Cell → ℕ
  | .lam j => j
  | .row j i => (k + 1) + j * (T + 2) + i
  | .run i => (k + 1) + (k + 1) * (T + 2) + i

theorem cellRank_injOn {k T : ℕ} {c d : Cell} (hc : c ∈ cellSet k T) (hd : d ∈ cellSet k T)
    (h : cellRank k T c = cellRank k T d) : c = d := by
  have row_lt : ∀ {j : ℕ}, j ≤ k → j * (T + 2) + (T + 2) ≤ (k + 1) * (T + 2) := by
    intro j hj
    have := Nat.mul_le_mul_right (T + 2) (Nat.succ_le_succ hj)
    rwa [Nat.succ_mul] at this
  have row_inj : ∀ {j i j' i' : ℕ}, i ≤ T → i' ≤ T → j * (T + 2) + i = j' * (T + 2) + i' → j < j' → False := by
    intro j i j' i' hi hi' h hj
    have := Nat.mul_le_mul_right (T + 2) (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at this
    omega
  cases c with
  | lam j =>
    have hj : j ≤ k := hc
    cases d with
    | lam j' => exact congrArg Cell.lam h
    | row j' i' =>
      have h' : j = (k + 1) + j' * (T + 2) + i' := h
      omega
    | run i' =>
      have h' : j = (k + 1) + (k + 1) * (T + 2) + i' := h
      omega
  | row j i =>
    have hj : j ≤ k ∧ i ≤ T := hc
    cases d with
    | lam j' =>
      have hj' : j' ≤ k := hd
      have h' : (k + 1) + j * (T + 2) + i = j' := h
      omega
    | row j' i' =>
      have hj' : j' ≤ k ∧ i' ≤ T := hd
      have h' : (k + 1) + j * (T + 2) + i = (k + 1) + j' * (T + 2) + i' := h
      have h2 : j * (T + 2) + i = j' * (T + 2) + i' := by omega
      rcases lt_trichotomy j j' with h3 | h3 | h3
      · exact (row_inj hj.2 hj'.2 h2 h3).elim
      · subst h3
        have h4 : i = i' := by omega
        rw [h4]
      · exact (row_inj hj'.2 hj.2 h2.symm h3).elim
    | run i' =>
      have h' : (k + 1) + j * (T + 2) + i = (k + 1) + (k + 1) * (T + 2) + i' := h
      have := row_lt hj.1
      omega
  | run i =>
    cases d with
    | lam j' =>
      have hj' : j' ≤ k := hd
      have h' : (k + 1) + (k + 1) * (T + 2) + i = j' := h
      omega
    | row j' i' =>
      have hj' : j' ≤ k ∧ i' ≤ T := hd
      have h' : (k + 1) + (k + 1) * (T + 2) + i = (k + 1) + j' * (T + 2) + i' := h
      have := row_lt hj'.1
      omega
    | run i' =>
      have h' : (k + 1) + (k + 1) * (T + 2) + i = (k + 1) + (k + 1) * (T + 2) + i' := h
      have h4 : i = i' := by omega
      rw [h4]

section Run

variable {Q A : Type} {M : QueueMachine Q A} {nq : Q → ℕ} {nm : A → ℕ} {q₀ : Q} {w : List A} {T : ℕ}

/-- A letter keeps a cell of the run or leads to a cell of a higher rank. -/
theorem cmv_rank {s : ℕ} {c d : Cell} (hc : c ∈ cellSet w.length T) (h : cmv M nq nm q₀ w T s c = some d) :
    d = c ∨ cellRank w.length T c < cellRank w.length T d := by
  cases c with
  | lam j =>
    have hj : j ≤ w.length := hc
    unfold cmv at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4
    · obtain rfl := Option.some.inj h
      right
      show j < (w.length + 1) + j * (T + 2) + j
      omega
    · obtain rfl := Option.some.inj h
      right
      show j < (w.length + 1) + j * (T + 2) + 0
      omega
    · obtain rfl := Option.some.inj h
      right
      exact Nat.lt_succ_self j
  | row j i =>
    unfold cmv at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4 h5 h6
    · obtain rfl := Option.some.inj h
      right
      show (w.length + 1) + j * (T + 2) + i < (w.length + 1) + j * (T + 2) + (i + 1)
      omega
    · obtain rfl := Option.some.inj h
      right
      show (w.length + 1) + j * (T + 2) + i < (w.length + 1) + (w.length + 1) * (T + 2) + i
      rw [h4, Nat.succ_mul]
      omega
    · obtain rfl := Option.some.inj h
      right
      show (w.length + 1) + j * (T + 2) + i < (w.length + 1) + (j + 1) * (T + 2) + i
      rw [Nat.succ_mul]
      omega
    · exact Or.inl (Option.some.inj h).symm
  | run i =>
    unfold cmv at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4 h5
    · obtain rfl := Option.some.inj h
      right
      show (w.length + 1) + (w.length + 1) * (T + 2) + i < (w.length + 1) + (w.length + 1) * (T + 2) + (i + 1)
      omega
    · obtain rfl := Option.some.inj h
      rcases Nat.eq_zero_or_pos (M.run (q₀, w) i).2.length with h6 | h6
      · left
        rw [h6, Nat.add_zero]
      · right
        show (w.length + 1) + (w.length + 1) * (T + 2) + i <
          (w.length + 1) + (w.length + 1) * (T + 2) + (i + (M.run (q₀, w) i).2.length)
        omega
    · exact Or.inl (Option.some.inj h).symm

/-- The ranks. The cells of a run have ranks. -/
theorem runSys_ranked : (runSys M nq nm q₀ w T).Ranked := by
  refine ⟨fun c => cellRank w.length T c.1, fun c d h => Subtype.ext (cellRank_injOn c.2 d.2 h), fun s c d h => ?_⟩
  have h1 := run_path (M := M) (nq := nq) (nm := nm) (q₀ := q₀) (w := w) (T := T) [s] c
  have h2 : (runSys M nq nm q₀ w T).path [s] c = some d := by
    show ((runSys M nq nm q₀ w T).mv s c).bind some = some d
    rw [opt_bind_self]
    exact h
  have h3 : pathC (cmv M nq nm q₀ w T) [s] c.1 = cmv M nq nm q₀ w T s c.1 := opt_bind_self _
  rw [h2, h3] at h1
  rcases cmv_rank c.2 h1.symm with h4 | h4
  · exact Or.inl (Subtype.ext h4)
  · exact Or.inr h4

end Run

/-- The separation with ranks. One finite system `rs` is closed under the exchange of the sides, and both
sides of each rule begin with the start letter or have no start letter. A primitive recursive map gives a rule for each
number. No computable function is `false` for the rules that a finite system of cells with ranks separates and `true`
for the rules with convertible sides. All letters are in a finite list. -/
theorem exists_ranked_system : ∃ (rs : List (List ℕ × List ℕ)) (pr : ℕ → List ℕ × List ℕ) (Γ : List ℕ),
    (∀ ρ ∈ rs, ρ.1 ≠ [] ∧ ρ.2 ≠ [] ∧ ρ.swap ∈ rs ∧ Shape ρ) ∧ Primrec pr ∧
      (∀ n, ∃ u, Ord u ∧ pr n = (2 :: (u ++ [5]), 2 :: (u ++ [6]))) ∧
        ((∀ ρ ∈ rs, ∀ s ∈ ρ.1 ++ ρ.2, s ∈ Γ) ∧ ∀ n, ∀ s ∈ (pr n).1 ++ (pr n).2, s ∈ Γ) ∧
          ¬ ∃ f : ℕ → Bool, Computable f ∧ ∀ n,
            ((∃ S : CellSys, S.Ranked ∧ (∀ ρ ∈ rs, S.Same ρ.1 ρ.2) ∧ S.Sep (pr n)) → f n = false) ∧
              (StrConv rs (pr n).1 (pr n).2 → f n = true) := by
  obtain ⟨Q, A, hQ, hA, M, q₀, z₀, z₁, nm, w, hz, hz₀, hz₁, hnm, hw, hne, hsep⟩ := exists_queue_machine
  obtain ⟨nq, hnq⟩ : ∃ nq : Q → ℕ, Function.Injective nq := by
    obtain ⟨n, ⟨e⟩⟩ := hQ.exists_equiv_fin
    exact ⟨fun q => e q, fun a b hab => e.injective (Fin.ext hab)⟩
  haveI := Fintype.ofFinite Q
  haveI := Fintype.ofFinite A
  let Ql : List Q := Finset.univ.toList
  let Al : List A := Finset.univ.toList
  have mQ : ∀ q, q ∈ Ql := fun q => Finset.mem_toList.2 (Finset.mem_univ q)
  have mA : ∀ b, b ∈ Al := fun b => Finset.mem_toList.2 (Finset.mem_univ b)
  let E := sysEqs M nq nm z₀ z₁ q₀ Ql Al
  let pr : ℕ → List ℕ × List ℕ := fun n => (probe ((w n).map nm) 5, probe ((w n).map nm) 6)
  let Γ : List ℕ := ((both E).flatMap fun ρ => ρ.1 ++ ρ.2) ++ ([2, 3, 4, 5, 6] ++ Al.map fun a => loadT (nm a))
  have hord : ∀ n, Ord (((w n).map nm).map loadT ++ [3, 4]) := by
    intro n s hs
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨m, _, rfl⟩ := List.mem_map.1 hs
      exact ord_tI m
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      omega
  have hform : ∀ n, pr n = (2 :: ((((w n).map nm).map loadT ++ [3, 4]) ++ [5]),
      2 :: ((((w n).map nm).map loadT ++ [3, 4]) ++ [6])) := fun n => by simp [pr, probe]
  have hpr : ∀ n b, b = 5 ∨ b = 6 → ∀ s ∈ probe ((w n).map nm) b, s ∈ Γ := by
    intro n b hb s hs
    refine List.mem_append_right _ ?_
    rcases List.mem_cons.1 hs with rfl | hs
    · exact List.mem_append_left _ (by decide)
    · rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hm
        exact List.mem_append_right _ (List.mem_map.2 ⟨a, mA a, rfl⟩)
      · refine List.mem_append_left _ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
        omega
  have hcells : ∀ {n T}, (M.run (q₀, w n) T).1 = z₀ → ∀ ρ ∈ both E, (runSys M nq nm q₀ (w n) T).Same ρ.1 ρ.2 := by
    intro n T hT ρ hρ
    obtain ⟨h1, _⟩ := cells_of_run (Ql := Ql) (Al := Al) hnq hnm hz hz₀ hz₁ hT
    rcases mem_both.1 hρ with h3 | h3
    · exact h1 _ h3
    · exact (h1 _ h3).symm
  obtain ⟨n₀, T₀, hT₀⟩ : ∃ n T, (M.run (q₀, w n) T).1 = z₀ := by
    by_contra h
    refine hsep ⟨fun _ => true, Computable.const true, fun n => ⟨?_, fun _ => rfl⟩⟩
    rintro ⟨T, hT⟩
    exact absurd ⟨n, T, hT⟩ h
  refine ⟨both E, pr, Γ, fun ρ hρ => ?_, ?_, fun n => ⟨_, hord n, hform n⟩,
    ⟨fun ρ hρ s hs => List.mem_append_left _ (List.mem_flatMap.2 ⟨ρ, hρ, hs⟩), fun n s hs => ?_⟩, ?_⟩
  · refine ⟨?_, ?_, mem_both.2 ?_, (hcells hT₀ ρ hρ).shape⟩
    · rcases mem_both.1 hρ with h | h
      · exact (sys_nonempty h).1
      · exact (sys_nonempty h).2
    · rcases mem_both.1 hρ with h | h
      · exact (sys_nonempty h).2
      · exact (sys_nonempty h).1
    · rcases mem_both.1 hρ with h | h
      · exact Or.inr h
      · exact Or.inl h
  · exact Primrec.pair ((probe_primrec 5).comp hw) ((probe_primrec 6).comp hw)
  · rcases List.mem_append.1 hs with hs | hs
    · exact hpr n 5 (Or.inl rfl) s hs
    · exact hpr n 6 (Or.inr rfl) s hs
  · rintro ⟨f, hf, h⟩
    refine hsep ⟨f, hf, fun n => ⟨?_, fun h1 => (h n).2 ?_⟩⟩
    · rintro ⟨T, hT⟩
      obtain ⟨_, h2⟩ := cells_of_run (Ql := Ql) (Al := Al) hnq hnm hz hz₀ hz₁ hT
      exact (h n).1 ⟨runSys M nq nm q₀ (w n) T, runSys_ranked, hcells hT, _, hord n, hform n, h2⟩
    · have h2 := merge_of_run (fun a => ((FreeMonoid.of a : FreeMonoid ℕ) : (convCon (both E)).Quotient))
        (fun e he => by
          rw [valW_conv, valW_conv]
          exact (Con.eq _).2 (.rel _ _ ⟨[], [], e, mem_both.2 (Or.inl he), by simp; rfl, by simp; rfl⟩))
        mQ mA hz hz₀ hz₁ (hne n) h1
      rw [valW_conv, valW_conv] at h2
      exact (Con.eq _).1 h2

end ObservationBoundary.Meta.MatrixTermination
