/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import ObservationBoundary.Meta.MatrixTermination.DPRM.Machine
import Mathlib.Computability.PartrecCode

import Mathlib.Tactic.Push

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Compilation of partial recursive codes

Adaptation of Cameron Freer, Hilbert10, tag v2.4.0, Hilbert10/Internal/.
The sources are grouped by subject. Imports, local scopes and proof steps target Lean 4.22.0-rc4.
The adjacent LICENSE contains the original Apache 2.0 license.
Sources: CodePair.lean CodePrec.lean CodeRfind.lean CodeMachine.lean
-/

/- CodePair.lean -/
section SourceCodePair

namespace Hilbert10

namespace RegisterMachine

/-- The applicative source semantics of `Code.pair`, as an existential. `cf`'s value is `a`,
`cg`'s is `b`, and the result is `Nat.pair a b` in that order. -/
theorem mem_eval_pair {f g : ℕ →. ℕ} {n y : ℕ} :
    y ∈ (Nat.pair <$> f n <*> g n) ↔ ∃ a ∈ f n, ∃ b ∈ g n, y = Nat.pair a b := by
  simp only [Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩

/-- The evaluation of `Code.pair` really is that applicative expression. -/
theorem mem_eval_code_pair {cf cg : Nat.Partrec.Code} {n y : ℕ} :
    y ∈ (Nat.Partrec.Code.pair cf cg).eval n ↔
      ∃ a ∈ cf.eval n, ∃ b ∈ cg.eval n, y = Nat.pair a b :=
  mem_eval_pair

variable (k k' : ℕ)

/-- `cf`'s block, starting at register `11`. -/
def embedF (i : Fin (k + 1)) : Fin (k + k' + 13) := ⟨11 + i.val, by omega⟩

/-- `cg`'s block, immediately after `cf`'s. -/
def embedG (j : Fin (k' + 1)) : Fin (k + k' + 13) := ⟨12 + k + j.val, by omega⟩

/-- `pairMachine`'s nine registers, onto `1`–`9`. -/
def embedP (i : Fin 9) : Fin (k + k' + 13) := ⟨1 + i.val, by omega⟩

variable {k k'}

@[simp] theorem embedF_val (i : Fin (k + 1)) : (embedF k k' i).val = 11 + i.val := rfl
@[simp] theorem embedG_val (j : Fin (k' + 1)) : (embedG k k' j).val = 12 + k + j.val := rfl
@[simp] theorem embedP_val (i : Fin 9) : (embedP k k' i).val = 1 + i.val := rfl

/-- The temporary that `copy` borrows: the one fixed controller register outside `0`–`9`. -/
def ten : Fin (k + k' + 13) := ⟨10, by omega⟩

theorem embedF_injective : Function.Injective (embedF k k') := by
  intro i j h
  exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem embedG_injective : Function.Injective (embedG k k') := by
  intro i j h
  exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem embedP_injective : Function.Injective (embedP k k') := by
  intro i j h
  exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem zero_ne_embedF (i : Fin (k + 1)) : (0 : Fin (k + k' + 13)) ≠ embedF k k' i := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem zero_ne_embedG (j : Fin (k' + 1)) : (0 : Fin (k + k' + 13)) ≠ embedG k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem ten_ne_embedF (i : Fin (k + 1)) : (ten : Fin (k + k' + 13)) ≠ embedF k k' i := by
  intro h; have := congrArg Fin.val h; simp [ten] at this; omega

theorem ten_ne_embedG (j : Fin (k' + 1)) :
    (ten : Fin (k + k' + 13)) ≠ embedG k k' j := by
  intro h; have := congrArg Fin.val h; simp [ten] at this; omega

theorem embedF_ne_embedG (i : Fin (k + 1)) (j : Fin (k' + 1)) :
    embedF k k' i ≠ embedG k k' j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem embedP_ne_embedF (i : Fin 9) (j : Fin (k + 1)) : embedP k k' i ≠ embedF k k' j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem embedP_ne_embedG (i : Fin 9) (j : Fin (k' + 1)) : embedP k k' i ≠ embedG k k' j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

/-- `pairMachine`'s block is exactly registers `1`–`9`, so the controller's fixed registers `0`
and `10` are outside it too. -/
theorem embedP_ne_zero (i : Fin 9) : embedP k k' i ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

theorem embedP_ne_ten (i : Fin 9) : embedP k k' i ≠ (ten : Fin (k + k' + 13)) := by
  intro h
  have := congrArg Fin.val h
  simp [ten] at this
  omega

theorem layout_cases (r : Fin (k + k' + 13)) :
    r = 0 ∨ (∃ i, r = embedP k k' i) ∨ r = ten ∨
      (∃ i, r = embedF k k' i) ∨ ∃ j, r = embedG k k' j := by
  have hr := r.isLt
  rcases (show r.val = 0 ∨ (1 ≤ r.val ∧ r.val ≤ 9) ∨ r.val = 10 ∨
      (11 ≤ r.val ∧ r.val ≤ 11 + k) ∨ 12 + k ≤ r.val by omega) with h | h | h | h | h
  · exact Or.inl (Fin.ext (by simpa using h))
  · exact Or.inr (Or.inl ⟨⟨r.val - 1, by omega⟩, Fin.ext (by simp [embedP]; omega)⟩)
  · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simpa [ten] using h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 11, by omega⟩, Fin.ext (by simp [embedF]; omega)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨r.val - 12 - k, by omega⟩, Fin.ext (by simp [embedG]; omega)⟩)))

variable (P : Program (k + 1)) (Q : Program (k' + 1))

/-- Unit 1: put the input where `cf` will read it. -/
def seedF : Program (k + k' + 13) := copy 0 (embedF k k' 0) ten

/-- Unit 3: save `cf`'s answer into register `1`, then seed `cg` from the untouched input.

Registers `1`, `2`, `3` are written as `embedP 0`, `embedP 1`, `embedP 2` throughout. They *are*
`pairMachine`'s two targets and its answer, so naming them that way records the connection and
keeps `Fin` numerals — whose `OfNat` goes through `%` — out of every proof. -/
def saveFSeedG : Program (k + k' + 13) :=
  seq (move (embedF k k' 0) (embedP k k' 0)) (copy 0 (embedG k k' 0) ten)

/-- Unit 5: save `cg`'s answer into register `2`, pair the two, and return the answer in `0`. -/
def saveGPair : Program (k + k' + 13) :=
  seq (move (embedG k k' 0) (embedP k k' 1)) (renameRegs (embedP k k') pairMachine)

/-- Unit 5b: discard the two operands and return the answer in register `0`. -/
def finishPair : Program (k + k' + 13) :=
  seq (clear (embedP k k' 0))
    (seq (clear (embedP k k' 1)) (seq (clear 0) (move (embedP k k' 2) 0)))

/-- Unit 5. -/
def saveGFinish : Program (k + k' + 13) :=
  seq (saveGPair (k := k) (k' := k')) (finishPair (k := k) (k' := k'))

/-- The whole controller. -/
def pairController : Program (k + k' + 13) :=
  seq (seedF (k := k) (k' := k'))
    (seq (renameRegs (embedF k k') P)
      (seq (saveFSeedG (k := k) (k' := k'))
        (seq (renameRegs (embedG k k') Q) (saveGFinish (k := k) (k' := k')))))

theorem zero_ne_ten : (0 : Fin (k + k' + 13)) ≠ ten := by
  intro h; have := congrArg Fin.val h; simp [ten] at this

/-- After unit 1: the input, and a copy of it where `cf` will read it. -/
def state1 (n : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedF k k' 0 then n else 0

/-- After calling `cf`: its answer sits in its own input register, the input is untouched. -/
def state2 (n a : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedF k k' 0 then a else 0

/-- After unit 3: `cf`'s answer saved, `cg` seeded from the still-untouched input. -/
def state3 (n a : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedP k k' 0 then a
    else if r = embedG k k' 0 then n else 0

/-- After calling `cg`. -/
def state4 (n a b : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedP k k' 0 then a
    else if r = embedG k k' 0 then b else 0

theorem run_seedF (n : ℕ) :
    ∃ N, (∀ m < N, (run (seedF (k := k) (k' := k')) ⟨0, unaryConfig (k + k' + 12) n⟩ m).pc <
        (seedF (k := k) (k' := k')).length) ∧
      run (seedF (k := k) (k' := k')) ⟨0, unaryConfig (k + k' + 12) n⟩ N =
        ⟨(seedF (k := k) (k' := k')).length, state1 n⟩ := by
  rw [seedF]
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := (0 : Fin (k + k' + 13))) (s := embedF k k' 0) (t := ten)
      (zero_ne_embedF 0) zero_ne_ten (Ne.symm (ten_ne_embedF 0)) (unaryConfig (k + k' + 12) n)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  refine congrArg _ (funext fun r => ?_)
  simp only [state1, unaryConfig, Function.update_apply]
  by_cases h1 : r = embedF k k' 0
  · subst h1; simp [(zero_ne_embedF 0).symm]
  · by_cases h2 : r = ten
    · subst h2; simp [h1, zero_ne_ten.symm]
    · simp [h1, h2]

/-- The disequalities among the controller's fixed registers and the two block entry points.
Collected once; every state transition below simplifies with the whole set. -/
theorem entry_ne (k k' : ℕ) :
    embedF k k' 0 ≠ 0 ∧ embedG k k' 0 ≠ 0 ∧ embedP k k' 0 ≠ 0 ∧ embedP k k' 1 ≠ 0 ∧
      embedP k k' 2 ≠ 0 ∧ (ten : Fin (k + k' + 13)) ≠ 0 ∧
      embedF k k' 0 ≠ embedG k k' 0 ∧ embedF k k' 0 ≠ embedP k k' 0 ∧
      embedF k k' 0 ≠ embedP k k' 1 ∧ embedF k k' 0 ≠ ten ∧
      embedG k k' 0 ≠ embedP k k' 0 ∧ embedG k k' 0 ≠ embedP k k' 1 ∧
      embedG k k' 0 ≠ ten ∧ embedP k k' 0 ≠ ten ∧ embedP k k' 1 ≠ ten ∧
      embedP k k' 0 ≠ embedP k k' 1 :=
  ⟨(zero_ne_embedF 0).symm, (zero_ne_embedG 0).symm, embedP_ne_zero 0, embedP_ne_zero 1,
    embedP_ne_zero 2, zero_ne_ten.symm, embedF_ne_embedG 0 0, (embedP_ne_embedF 0 0).symm,
    (embedP_ne_embedF 1 0).symm, (ten_ne_embedF 0).symm, (embedP_ne_embedG 0 0).symm,
    (embedP_ne_embedG 1 0).symm, (ten_ne_embedG 0).symm, embedP_ne_ten 0, embedP_ne_ten 1,
    fun h => absurd (embedP_injective h) (by decide)⟩

theorem run_saveFSeedG (n a : ℕ) :
    ∃ N, (∀ m < N, (run (saveFSeedG (k := k) (k' := k')) ⟨0, state2 n a⟩ m).pc <
        (saveFSeedG (k := k) (k' := k')).length) ∧
      run (saveFSeedG (k := k) (k' := k')) ⟨0, state2 n a⟩ N =
        ⟨(saveFSeedG (k := k) (k' := k')).length, state3 n a⟩ := by
  obtain ⟨f0, g0, p0, p1, p2, t0, fg, fp0, fp1, ft, gp0, gp1, gt, p0t, p1t, p01⟩ := entry_ne k k'
  have f0' := f0.symm; have g0' := g0.symm; have p0' := p0.symm; have p1' := p1.symm
  have p2' := p2.symm; have t0' := t0.symm; have fg' := fg.symm; have fp0' := fp0.symm
  have fp1' := fp1.symm; have ft' := ft.symm; have gp0' := gp0.symm; have gp1' := gp1.symm
  have gt' := gt.symm; have p0t' := p0t.symm; have p1t' := p1t.symm; have p01' := p01.symm
  rw [saveFSeedG]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move (Ne.symm (embedP_ne_embedF 0 0))).seq
      (realises_copy (r := (0 : Fin (k + k' + 13))) (s := embedG k k' 0) (t := ten)
        (zero_ne_embedG 0) zero_ne_ten (Ne.symm (ten_ne_embedG 0)))) (state2 n a)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  refine congrArg _ (funext fun r => ?_)
  simp only [state2, state3]
  by_cases h1 : r = embedG k k' 0
  · subst h1
    simp_all
  · by_cases h2 : r = ten
    · subst h2
      simp_all
    · by_cases h3 : r = embedF k k' 0
      · subst h3
        simp_all
      · by_cases h4 : r = embedP k k' 0
        · subst h4
          simp_all
        · simp_all

theorem callState_state1 (n a : ℕ) :
    callState (embedF k k') (state1 (k := k) (k' := k') n) a = state2 n a := by
  classical
  funext r
  by_cases hrng : ∃ i, r = embedF k k' i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply embedF_injective]
    simp only [state2, if_neg (Ne.symm (zero_ne_embedF i))]
    by_cases hi : i = 0
    · subst hi; simp
    · rw [if_neg fun h => hi (embedF_injective h), unaryConfig_of_ne hi]
  · push_neg at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp only [state1, state2, if_neg (hrng 0)]

theorem callState_state3 (n a b : ℕ) :
    callState (embedG k k') (state3 (k := k) (k' := k') n a) b = state4 n a b := by
  classical
  funext r
  by_cases hrng : ∃ j, r = embedG k k' j
  · obtain ⟨j, rfl⟩ := hrng
    rw [callState_apply embedG_injective]
    simp only [state4, if_neg (Ne.symm (zero_ne_embedG j)),
      if_neg (embedP_ne_embedG 0 j).symm]
    by_cases hj : j = 0
    · subst hj; simp
    · rw [if_neg fun h => hj (embedG_injective h), unaryConfig_of_ne hj]
  · push_neg at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp only [state3, state4, if_neg (hrng 0)]

/-- After `pairMachine`: both operands still present, the answer beside them. -/
def state5 (n a b : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedP k k' 0 then a
    else if r = embedP k k' 1 then b
    else if r = embedP k k' 2 then Nat.pair a b else 0

theorem run_saveGPair (n a b : ℕ) :
    ∃ N, (∀ m < N, (run (saveGPair (k := k) (k' := k')) ⟨0, state4 n a b⟩ m).pc <
        (saveGPair (k := k) (k' := k')).length) ∧
      run (saveGPair (k := k) (k' := k')) ⟨0, state4 n a b⟩ N =
        ⟨(saveGPair (k := k) (k' := k')).length, state5 n a b⟩ := by
  obtain ⟨f0, g0, p0, p1, p2, t0, fg, fp0, fp1, ft, gp0, gp1, gt, p0t, p1t, p01⟩ := entry_ne k k'
  have f0' := f0.symm; have g0' := g0.symm; have p0' := p0.symm; have p1' := p1.symm
  have p2' := p2.symm; have t0' := t0.symm; have fg' := fg.symm; have fp0' := fp0.symm
  have fp1' := fp1.symm; have ft' := ft.symm; have gp0' := gp0.symm; have gp1' := gp1.symm
  have gt' := gt.symm; have p0t' := p0t.symm; have p1t' := p1t.symm; have p01' := p01.symm
  have pz : ∀ i : Fin 9, embedP k k' i ≠ 0 := embedP_ne_zero
  have pz' : ∀ i : Fin 9, (0 : Fin (k + k' + 13)) ≠ embedP k k' i :=
    fun i => (embedP_ne_zero i).symm
  have pt : ∀ i : Fin 9, embedP k k' i ≠ ten := embedP_ne_ten
  have pt' : ∀ i : Fin 9, (ten : Fin (k + k' + 13)) ≠ embedP k k' i :=
    fun i => (embedP_ne_ten i).symm
  have pf : ∀ (i : Fin 9) (j : Fin (k + 1)), embedP k k' i ≠ embedF k k' j := embedP_ne_embedF
  have pf' : ∀ (j : Fin (k + 1)) (i : Fin 9), embedF k k' j ≠ embedP k k' i :=
    fun j i => (embedP_ne_embedF i j).symm
  have pg : ∀ (i : Fin 9) (j : Fin (k' + 1)), embedP k k' i ≠ embedG k k' j := embedP_ne_embedG
  have pg' : ∀ (j : Fin (k' + 1)) (i : Fin 9), embedG k k' j ≠ embedP k k' i :=
    fun j i => (embedP_ne_embedG i j).symm
  have fz : ∀ i : Fin (k + 1), embedF k k' i ≠ 0 := fun i => (zero_ne_embedF i).symm
  have gz : ∀ j : Fin (k' + 1), embedG k k' j ≠ 0 := fun j => (zero_ne_embedG j).symm
  have hblock : (fun i => if i = embedG k k' 0 then 0
      else if i = embedP k k' 1 then
        state4 (k := k) (k' := k') n a b (embedP k k' 1) +
          state4 (k := k) (k' := k') n a b (embedG k k' 0)
      else state4 (k := k) (k' := k') n a b i) ∘ embedP k k' =
      fun j => if j = 0 then a else if j = 1 then b else 0 := by
    funext j
    fin_cases j <;>
      simp_all [state4, embedP_injective.eq_iff, embedP_ne_zero, embedP_ne_embedG]
  rw [saveGPair]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move gp1).seq
      (realises_pairMachine.renameRegs_blockState embedP_injective)) (state4 n a b)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  dsimp only
  rcases layout_cases r with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [blockState_of_not_mem _ _ (fun i => (embedP_ne_zero i).symm)]
    simp_all [state4, state5]
  · rw [blockState_apply embedP_injective, hblock]
    simp only [state5]
    fin_cases i <;> simp_all [state4, embedP_injective.eq_iff]
  · rw [blockState_of_not_mem _ _ (fun i => (embedP_ne_ten i).symm)]
    simp_all [state4, state5]
  · rw [blockState_of_not_mem _ _ (fun j => (embedP_ne_embedF j i).symm)]
    simp_all [state4, state5]
  · rw [blockState_of_not_mem _ _ (fun i => (embedP_ne_embedG i j).symm)]
    simp_all [state4, state5, embedG_injective.eq_iff]

theorem run_finishPair (n a b : ℕ) :
    ∃ N, (∀ m < N, (run (finishPair (k := k) (k' := k')) ⟨0, state5 n a b⟩ m).pc <
        (finishPair (k := k) (k' := k')).length) ∧
      run (finishPair (k := k) (k' := k')) ⟨0, state5 n a b⟩ N =
        ⟨(finishPair (k := k) (k' := k')).length,
          unaryConfig (k + k' + 12) (Nat.pair a b)⟩ := by
  obtain ⟨f0, g0, p0, p1, p2, t0, fg, fp0, fp1, ft, gp0, gp1, gt, p0t, p1t, p01⟩ := entry_ne k k'
  have f0' := f0.symm; have g0' := g0.symm; have p0' := p0.symm; have p1' := p1.symm
  have p2' := p2.symm; have t0' := t0.symm; have p01' := p01.symm
  have pz : ∀ i : Fin 9, embedP k k' i ≠ 0 := embedP_ne_zero
  have pz' : ∀ i : Fin 9, (0 : Fin (k + k' + 13)) ≠ embedP k k' i :=
    fun i => (embedP_ne_zero i).symm
  have pt : ∀ i : Fin 9, embedP k k' i ≠ ten := embedP_ne_ten
  have pt' : ∀ i : Fin 9, (ten : Fin (k + k' + 13)) ≠ embedP k k' i :=
    fun i => (embedP_ne_ten i).symm
  have pf : ∀ (i : Fin 9) (j : Fin (k + 1)), embedP k k' i ≠ embedF k k' j := embedP_ne_embedF
  have pf' : ∀ (j : Fin (k + 1)) (i : Fin 9), embedF k k' j ≠ embedP k k' i :=
    fun j i => (embedP_ne_embedF i j).symm
  have pg : ∀ (i : Fin 9) (j : Fin (k' + 1)), embedP k k' i ≠ embedG k k' j := embedP_ne_embedG
  have pg' : ∀ (j : Fin (k' + 1)) (i : Fin 9), embedG k k' j ≠ embedP k k' i :=
    fun j i => (embedP_ne_embedG i j).symm
  have fz : ∀ i : Fin (k + 1), embedF k k' i ≠ 0 := fun i => (zero_ne_embedF i).symm
  have gz : ∀ j : Fin (k' + 1), embedG k k' j ≠ 0 := fun j => (zero_ne_embedG j).symm
  rw [finishPair]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_clear (embedP k k' 0)).seq
      ((realises_clear (embedP k k' 1)).seq
        ((realises_clear (0 : Fin (k + k' + 13))).seq (realises_move p2)))) (state5 n a b)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  dsimp only
  rcases layout_cases r with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · simp_all [state5, unaryConfig, embedP_injective.eq_iff]
  · simp only [Function.update_apply]
    fin_cases i <;>
      simp_all [state5, unaryConfig, embedP_injective.eq_iff]
  · simp_all [state5, unaryConfig]
  · simp_all [state5, unaryConfig]
  · simp_all [state5, unaryConfig]

/-- Unit 5, the two halves spliced. -/
theorem run_saveGFinish (n a b : ℕ) :
    ∃ N, (∀ m < N, (run (saveGFinish (k := k) (k' := k')) ⟨0, state4 n a b⟩ m).pc <
        (saveGFinish (k := k) (k' := k')).length) ∧
      run (saveGFinish (k := k) (k' := k')) ⟨0, state4 n a b⟩ N =
        ⟨(saveGFinish (k := k) (k' := k')).length,
          unaryConfig (k + k' + 12) (Nat.pair a b)⟩ := by
  obtain ⟨N1, h1in, h1ex⟩ := run_saveGPair (k := k) (k' := k') n a b
  obtain ⟨N2, h2in, h2ex⟩ := run_finishPair (k := k) (k' := k') n a b
  exact ⟨N1 + N2, join_exit h1in h1ex h2in h2ex⟩

theorem CleanPartComputesUnary.pair {P : Program (k + 1)} {Q : Program (k' + 1)}
    {f g : ℕ →. ℕ} (hf : CleanPartComputesUnary P f) (hg : CleanPartComputesUnary Q g) :
    CleanPartComputesUnary (pairController P Q) fun n => Nat.pair <$> f n <*> g n := by
  intro n
  have hxF : state1 (k := k) (k' := k') n (embedF k k' 0) = n := by
    simp [state1, (zero_ne_embedF 0).symm]
  have hcF : ∀ i, i ≠ 0 → state1 (k := k) (k' := k') n (embedF k k' i) = 0 := by
    intro i hi
    have hne : embedF k k' i ≠ embedF k k' 0 := fun h => hi (embedF_injective h)
    simp [state1, (zero_ne_embedF i).symm, hne]
  have hxG : ∀ a, state3 (k := k) (k' := k') n a (embedG k k' 0) = n := by
    intro a
    simp [state3, (zero_ne_embedG 0).symm, (embedP_ne_embedG 0 0).symm]
  have hcG : ∀ a j, j ≠ 0 → state3 (k := k) (k' := k') n a (embedG k k' j) = 0 := by
    intro a j hj
    have hne : embedG k k' j ≠ embedG k k' 0 := fun h => hj (embedG_injective h)
    simp [state3, (zero_ne_embedG j).symm, (embedP_ne_embedG 0 j).symm, hne]
  refine ⟨fun y hy => ?_, fun hh => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_eval_pair.mp hy
    obtain ⟨N1, i1, e1⟩ := run_seedF (k := k) (k' := k') n
    obtain ⟨N2, i2, e2⟩ := hf.call_exit embedF_injective hxF hcF ha
    rw [callState_state1] at e2
    obtain ⟨N3, i3, e3⟩ := run_saveFSeedG (k := k) (k' := k') n a
    obtain ⟨N4, i4, e4⟩ := hg.call_exit embedG_injective (hxG a) (hcG a) hb
    rw [callState_state3] at e4
    obtain ⟨N5, i5, e5⟩ := run_saveGFinish (k := k) (k' := k') n a b
    obtain ⟨j45, f45⟩ := join_exit i4 e4 i5 e5
    obtain ⟨j345, f345⟩ := join_exit i3 e3 j45 f45
    obtain ⟨j2345, f2345⟩ := join_exit i2 e2 j345 f345
    exact ⟨N1 + (N2 + (N3 + (N4 + N5))), join_exit i1 e1 j2345 f2345⟩
  · -- peel the seeding block, reaching the first call
    obtain ⟨N1, i1, e1⟩ := run_seedF (k := k) (k' := k') n
    have h1 := (halts_append_of_exits i1 (by rw [e1])).mp hh
    rw [show (run (seedF (k := k) (k' := k')) ⟨0, unaryConfig (k + k' + 12) n⟩ N1).regs =
      state1 n from by rw [e1]] at h1
    -- the first call halts, so `f n` converges
    have hdf := (hf.call_halts_iff embedF_injective hxF hcF).mp (halts_prefix_of_halts_append h1)
    obtain ⟨N2, i2, e2⟩ := hf.call_exit embedF_injective hxF hcF (Part.get_mem hdf)
    rw [callState_state1] at e2
    have h2 := (halts_append_of_exits i2 (by rw [e2])).mp h1
    rw [show (run (renameRegs (embedF k k') P) ⟨0, state1 n⟩ N2).regs =
      state2 n ((f n).get hdf) from by rw [e2]] at h2
    -- peel the saving-and-seeding block, reaching the second call
    obtain ⟨N3, i3, e3⟩ := run_saveFSeedG (k := k) (k' := k') n ((f n).get hdf)
    have h3 := (halts_append_of_exits i3 (by rw [e3])).mp h2
    rw [show (run (saveFSeedG (k := k) (k' := k')) ⟨0, state2 n ((f n).get hdf)⟩ N3).regs =
      state3 n ((f n).get hdf) from by rw [e3]] at h3
    have hdg := (hg.call_halts_iff embedG_injective (hxG _) (hcG _)).mp
      (halts_prefix_of_halts_append h3)
    exact Part.dom_iff_mem.mpr ⟨Nat.pair ((f n).get hdf) ((g n).get hdg),
      mem_eval_pair.mpr ⟨_, Part.get_mem hdf, _, Part.get_mem hdg, rfl⟩⟩

/-- **`Code.pair`.** A corollary of the closure theorem and nothing else: the two `mem_` lemmas
identify the applicative source semantics with the existential the machine proof used. -/
theorem CleanPartComputesUnary.codePair {P : Program (k + 1)} {Q : Program (k' + 1)}
    {cf cg : Nat.Partrec.Code} (hf : CleanPartComputesUnary P cf.eval)
    (hg : CleanPartComputesUnary Q cg.eval) :
    CleanPartComputesUnary (pairController P Q) (Nat.Partrec.Code.pair cf cg).eval :=
  (hf.pair hg).congr fun n => Part.ext fun y => by rw [mem_eval_code_pair, mem_eval_pair]

end RegisterMachine

end Hilbert10

end SourceCodePair

/- CodePrec.lean -/
section SourceCodePrec

namespace Hilbert10

namespace RegisterMachine

open Nat.Partrec (Code)

/-- The primitive-recursion recurrence, named. `a` is the preserved parameter, `k` the index, and
the accumulator is threaded through the bind. -/
def precSem (f g : ℕ →. ℕ) (a : ℕ) : ℕ → Part ℕ
  | 0 => f a
  | k + 1 => precSem f g a k >>= fun acc => g (Nat.pair a (Nat.pair k acc))

@[simp] theorem precSem_zero (f g : ℕ →. ℕ) (a : ℕ) : precSem f g a 0 = f a := rfl

theorem precSem_succ (f g : ℕ →. ℕ) (a k : ℕ) :
    precSem f g a (k + 1) = precSem f g a k >>= fun acc => g (Nat.pair a (Nat.pair k acc)) :=
  rfl

/-- The step of the recurrence, as an existential — the form the loop's one-turn theorem wants. -/
theorem mem_precSem_succ {f g : ℕ →. ℕ} {a k y : ℕ} :
    y ∈ precSem f g a (k + 1) ↔
      ∃ acc ∈ precSem f g a k, y ∈ g (Nat.pair a (Nat.pair k acc)) := by
  rw [precSem_succ]
  exact Part.mem_bind_iff

/-- The base case converges whenever any later stage does. This is what lets the controller's
completeness proof invoke the base machine at all. -/
theorem mem_precSem_base {f g : ℕ →. ℕ} {a n y : ℕ} (hy : y ∈ precSem f g a n) :
    ∃ acc, acc ∈ f a := by
  induction n generalizing y with
  | zero => exact ⟨y, hy⟩
  | succ n ih =>
    obtain ⟨mid, hmid, _⟩ := mem_precSem_succ.mp hy
    exact ih hmid

/-- **The bridge.** `Code.prec`'s evaluation on a paired input is the recurrence. -/
theorem eval_prec_eq (cf cg : Code) (a n : ℕ) :
    (Code.prec cf cg).eval (Nat.pair a n) = precSem cf.eval cg.eval a n := by
  induction n with
  | zero => rw [Code.eval_prec_zero, precSem_zero]
  | succ n ih => rw [Code.eval_prec_succ, ih, precSem_succ]

/-- The same for an arbitrary input, which is what the machine actually receives. -/
theorem eval_prec_unpair (cf cg : Code) (x : ℕ) :
    (Code.prec cf cg).eval x = precSem cf.eval cg.eval x.unpair.1 x.unpair.2 := by
  conv_lhs => rw [← Nat.pair_unpair x]
  exact eval_prec_eq cf cg _ _

/-- The loop invariant's semantic step: one successful call to the step machine advances the
accumulator from stage `k` to stage `k + 1`. -/
theorem mem_precSem_step {f g : ℕ →. ℕ} {a k acc acc' : ℕ} (h : acc ∈ precSem f g a k)
    (h' : acc' ∈ g (Nat.pair a (Nat.pair k acc))) : acc' ∈ precSem f g a (k + 1) :=
  mem_precSem_succ.mpr ⟨acc, h, h'⟩

variable (k k')

/-- The parameter `a`. -/ def rA : Fin (k + k' + 32) := ⟨1, by omega⟩
/-- The current index. -/ def rK : Fin (k + k' + 32) := ⟨2, by omega⟩
/-- The remaining iterations. -/ def rR : Fin (k + k' + 32) := ⟨3, by omega⟩
/-- The accumulator. -/ def rAcc : Fin (k + k' + 32) := ⟨4, by omega⟩
/-- The temporary `copy` borrows. -/ def rTmp : Fin (k + k' + 32) := ⟨5, by omega⟩

/-- The inner pairing block, for `Nat.pair k acc`. -/
def embedPairA (i : Fin 9) : Fin (k + k' + 32) := ⟨6 + i.val, by omega⟩

/-- The outer pairing block, for `Nat.pair a` of the inner result. -/
def embedPairB (i : Fin 9) : Fin (k + k' + 32) := ⟨15 + i.val, by omega⟩

/-- The `unpairLoop` block. -/
def embedUnpair (i : Fin 6) : Fin (k + k' + 32) := ⟨24 + i.val, by omega⟩

/-- The base callee's block. -/
def embedBase (i : Fin (k + 1)) : Fin (k + k' + 32) := ⟨30 + i.val, by omega⟩

/-- The step callee's block. -/
def embedStep (j : Fin (k' + 1)) : Fin (k + k' + 32) := ⟨31 + k + j.val, by omega⟩

variable {k k'}

@[simp] theorem rA_val : (rA k k').val = 1 := rfl
@[simp] theorem rK_val : (rK k k').val = 2 := rfl
@[simp] theorem rR_val : (rR k k').val = 3 := rfl
@[simp] theorem rAcc_val : (rAcc k k').val = 4 := rfl
@[simp] theorem rTmp_val : (rTmp k k').val = 5 := rfl
@[simp] theorem embedPairA_val (i : Fin 9) : (embedPairA k k' i).val = 6 + i.val := rfl
@[simp] theorem embedPairB_val (i : Fin 9) : (embedPairB k k' i).val = 15 + i.val := rfl
@[simp] theorem embedUnpair_val (i : Fin 6) : (embedUnpair k k' i).val = 24 + i.val := rfl
@[simp] theorem embedBase_val (i : Fin (k + 1)) : (embedBase k k' i).val = 30 + i.val := rfl
@[simp] theorem embedStep_val (j : Fin (k' + 1)) :
    (embedStep k k' j).val = 31 + k + j.val := rfl

theorem embedPairA_injective : Function.Injective (embedPairA k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem embedPairB_injective : Function.Injective (embedPairB k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem embedUnpair_injective : Function.Injective (embedUnpair k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem embedBase_injective : Function.Injective (embedBase k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem embedStep_injective : Function.Injective (embedStep k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-- **The layout is exhaustive**: `6 + 9 + 9 + 6 + (k+1) + (k'+1) = k + k' + 32`. -/
theorem precLayout_cases (r : Fin (k + k' + 32)) :
    r = 0 ∨ r = rA k k' ∨ r = rK k k' ∨ r = rR k k' ∨ r = rAcc k k' ∨ r = rTmp k k' ∨
      (∃ i, r = embedPairA k k' i) ∨ (∃ i, r = embedPairB k k' i) ∨
      (∃ i, r = embedUnpair k k' i) ∨ (∃ i, r = embedBase k k' i) ∨
      ∃ j, r = embedStep k k' j := by
  have hr := r.isLt
  rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨
      (6 ≤ r.val ∧ r.val ≤ 14) ∨ (15 ≤ r.val ∧ r.val ≤ 23) ∨ (24 ≤ r.val ∧ r.val ≤ 29) ∨
      (30 ≤ r.val ∧ r.val ≤ 30 + k) ∨ 31 + k ≤ r.val by omega)
    with h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (Fin.ext (by simpa using h))
  · exact Or.inr (Or.inl (Fin.ext (by simpa using h)))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 6, by omega⟩, Fin.ext (by simp; omega)⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 15, by omega⟩, Fin.ext (by simp; omega)⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 24, by omega⟩, Fin.ext (by simp; omega)⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 30, by omega⟩, Fin.ext (by simp; omega)⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨r.val - 31 - k, by omega⟩, Fin.ext (by simp; omega)⟩)))))))))

theorem precFixed_ne :
    (0 : Fin (k + k' + 32)) ≠ rA k k' ∧ (0 : Fin (k + k' + 32)) ≠ rK k k' ∧
    (0 : Fin (k + k' + 32)) ≠ rR k k' ∧ (0 : Fin (k + k' + 32)) ≠ rAcc k k' ∧
    (0 : Fin (k + k' + 32)) ≠ rTmp k k' ∧ rA k k' ≠ rK k k' ∧ rA k k' ≠ rR k k' ∧
    rA k k' ≠ rAcc k k' ∧ rA k k' ≠ rTmp k k' ∧ rK k k' ≠ rR k k' ∧ rK k k' ≠ rAcc k k' ∧
    rK k k' ≠ rTmp k k' ∧ rR k k' ≠ rAcc k k' ∧ rR k k' ≠ rTmp k k' ∧ rAcc k k' ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this)

theorem embedPairA_ne_fixed (i : Fin 9) :
    embedPairA k k' i ≠ 0 ∧ embedPairA k k' i ≠ rA k k' ∧ embedPairA k k' i ≠ rK k k' ∧
    embedPairA k k' i ≠ rR k k' ∧ embedPairA k k' i ≠ rAcc k k' ∧
    embedPairA k k' i ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)

theorem embedPairB_ne_fixed (i : Fin 9) :
    embedPairB k k' i ≠ 0 ∧ embedPairB k k' i ≠ rA k k' ∧ embedPairB k k' i ≠ rK k k' ∧
    embedPairB k k' i ≠ rR k k' ∧ embedPairB k k' i ≠ rAcc k k' ∧
    embedPairB k k' i ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)

theorem embedUnpair_ne_fixed (i : Fin 6) :
    embedUnpair k k' i ≠ 0 ∧ embedUnpair k k' i ≠ rA k k' ∧ embedUnpair k k' i ≠ rK k k' ∧
    embedUnpair k k' i ≠ rR k k' ∧ embedUnpair k k' i ≠ rAcc k k' ∧
    embedUnpair k k' i ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)

theorem embedBase_ne_fixed (i : Fin (k + 1)) :
    embedBase k k' i ≠ 0 ∧ embedBase k k' i ≠ rA k k' ∧ embedBase k k' i ≠ rK k k' ∧
    embedBase k k' i ≠ rR k k' ∧ embedBase k k' i ≠ rAcc k k' ∧
    embedBase k k' i ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)

theorem embedStep_ne_fixed (j : Fin (k' + 1)) :
    embedStep k k' j ≠ 0 ∧ embedStep k k' j ≠ rA k k' ∧ embedStep k k' j ≠ rK k k' ∧
    embedStep k k' j ≠ rR k k' ∧ embedStep k k' j ≠ rAcc k k' ∧
    embedStep k k' j ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)

theorem embedPairA_ne_embedPairB (i j : Fin 9) : embedPairA k k' i ≠ embedPairB k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedPairA_ne_embedUnpair (i : Fin 9) (j : Fin 6) :
    embedPairA k k' i ≠ embedUnpair k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedPairA_ne_embedBase (i : Fin 9) (j : Fin (k + 1)) :
    embedPairA k k' i ≠ embedBase k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedPairA_ne_embedStep (i : Fin 9) (j : Fin (k' + 1)) :
    embedPairA k k' i ≠ embedStep k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedPairB_ne_embedUnpair (i : Fin 9) (j : Fin 6) :
    embedPairB k k' i ≠ embedUnpair k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedPairB_ne_embedBase (i : Fin 9) (j : Fin (k + 1)) :
    embedPairB k k' i ≠ embedBase k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedPairB_ne_embedStep (i : Fin 9) (j : Fin (k' + 1)) :
    embedPairB k k' i ≠ embedStep k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedUnpair_ne_embedBase (i : Fin 6) (j : Fin (k + 1)) :
    embedUnpair k k' i ≠ embedBase k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedUnpair_ne_embedStep (i : Fin 6) (j : Fin (k' + 1)) :
    embedUnpair k k' i ≠ embedStep k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedBase_ne_embedStep (i : Fin (k + 1)) (j : Fin (k' + 1)) :
    embedBase k k' i ≠ embedStep k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/- The same facts in the reverse orientation.

A register condition reaches `simp` as an *equation*, so the canonical disequality bundle only
fires if the equation is already the right way round. `ne_comm` cannot help — it acts on
disequalities. `eq_comm` can, but only sometimes: it normalises by term order, which puts
`rA k k' = embedPairA k k' i` the useful way round but leaves `0 = embedPairA k k' i` and
`embedBase k k' i = embedPairA k k' j` untouched, because a numeral and a differently-named
embedding order the other way. Rather than depend on which way `simp` happens to orient a given
pair, both directions are stated. Bundled, so this is sixteen declarations rather than
fifty-five. -/
theorem precFixed_ne' :
    rA k k' ≠ (0 : Fin (k + k' + 32)) ∧ rK k k' ≠ (0 : Fin (k + k' + 32)) ∧
    rR k k' ≠ (0 : Fin (k + k' + 32)) ∧ rAcc k k' ≠ (0 : Fin (k + k' + 32)) ∧
    rTmp k k' ≠ (0 : Fin (k + k' + 32)) ∧ rK k k' ≠ rA k k' ∧ rR k k' ≠ rA k k' ∧
    rAcc k k' ≠ rA k k' ∧ rTmp k k' ≠ rA k k' ∧ rR k k' ≠ rK k k' ∧ rAcc k k' ≠ rK k k' ∧
    rTmp k k' ≠ rK k k' ∧ rAcc k k' ≠ rR k k' ∧ rTmp k k' ≠ rR k k' ∧ rTmp k k' ≠ rAcc k k' :=
  ⟨precFixed_ne.1.symm, precFixed_ne.2.1.symm, precFixed_ne.2.2.1.symm,
    precFixed_ne.2.2.2.1.symm, precFixed_ne.2.2.2.2.1.symm, precFixed_ne.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.1.symm, precFixed_ne.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.1.symm, precFixed_ne.2.2.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.1.symm, precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm⟩

theorem embedPairA_ne_fixed' (i : Fin 9) :
    (0 : Fin (k + k' + 32)) ≠ embedPairA k k' i ∧ rA k k' ≠ embedPairA k k' i ∧
    rK k k' ≠ embedPairA k k' i ∧
    rR k k' ≠ embedPairA k k' i ∧ rAcc k k' ≠ embedPairA k k' i ∧ rTmp k k' ≠ embedPairA k k' i :=
  ⟨(embedPairA_ne_fixed i).1.symm, (embedPairA_ne_fixed i).2.1.symm,
    (embedPairA_ne_fixed i).2.2.1.symm,
    (embedPairA_ne_fixed i).2.2.2.1.symm, (embedPairA_ne_fixed i).2.2.2.2.1.symm,
    (embedPairA_ne_fixed i).2.2.2.2.2.symm⟩

theorem embedPairB_ne_fixed' (i : Fin 9) :
    (0 : Fin (k + k' + 32)) ≠ embedPairB k k' i ∧ rA k k' ≠ embedPairB k k' i ∧
    rK k k' ≠ embedPairB k k' i ∧
    rR k k' ≠ embedPairB k k' i ∧ rAcc k k' ≠ embedPairB k k' i ∧ rTmp k k' ≠ embedPairB k k' i :=
  ⟨(embedPairB_ne_fixed i).1.symm, (embedPairB_ne_fixed i).2.1.symm,
    (embedPairB_ne_fixed i).2.2.1.symm,
    (embedPairB_ne_fixed i).2.2.2.1.symm, (embedPairB_ne_fixed i).2.2.2.2.1.symm,
    (embedPairB_ne_fixed i).2.2.2.2.2.symm⟩

theorem embedUnpair_ne_fixed' (i : Fin 6) :
    (0 : Fin (k + k' + 32)) ≠ embedUnpair k k' i ∧ rA k k' ≠ embedUnpair k k' i ∧
    rK k k' ≠ embedUnpair k k' i ∧
    rR k k' ≠ embedUnpair k k' i ∧ rAcc k k' ≠ embedUnpair k k' i ∧
    rTmp k k' ≠ embedUnpair k k' i :=
  ⟨(embedUnpair_ne_fixed i).1.symm, (embedUnpair_ne_fixed i).2.1.symm,
    (embedUnpair_ne_fixed i).2.2.1.symm,
    (embedUnpair_ne_fixed i).2.2.2.1.symm, (embedUnpair_ne_fixed i).2.2.2.2.1.symm,
    (embedUnpair_ne_fixed i).2.2.2.2.2.symm⟩

theorem embedBase_ne_fixed' (i : Fin (k + 1)) :
    (0 : Fin (k + k' + 32)) ≠ embedBase k k' i ∧ rA k k' ≠ embedBase k k' i ∧
    rK k k' ≠ embedBase k k' i ∧
    rR k k' ≠ embedBase k k' i ∧ rAcc k k' ≠ embedBase k k' i ∧ rTmp k k' ≠ embedBase k k' i :=
  ⟨(embedBase_ne_fixed i).1.symm, (embedBase_ne_fixed i).2.1.symm,
    (embedBase_ne_fixed i).2.2.1.symm,
    (embedBase_ne_fixed i).2.2.2.1.symm, (embedBase_ne_fixed i).2.2.2.2.1.symm,
    (embedBase_ne_fixed i).2.2.2.2.2.symm⟩

theorem embedStep_ne_fixed' (i : Fin (k' + 1)) :
    (0 : Fin (k + k' + 32)) ≠ embedStep k k' i ∧ rA k k' ≠ embedStep k k' i ∧
    rK k k' ≠ embedStep k k' i ∧
    rR k k' ≠ embedStep k k' i ∧ rAcc k k' ≠ embedStep k k' i ∧ rTmp k k' ≠ embedStep k k' i :=
  ⟨(embedStep_ne_fixed i).1.symm, (embedStep_ne_fixed i).2.1.symm,
    (embedStep_ne_fixed i).2.2.1.symm,
    (embedStep_ne_fixed i).2.2.2.1.symm, (embedStep_ne_fixed i).2.2.2.2.1.symm,
    (embedStep_ne_fixed i).2.2.2.2.2.symm⟩

theorem embedPairB_ne_embedPairA (i : Fin 9) (j : Fin 9) : embedPairB k k' i ≠ embedPairA k k' j :=
  (embedPairA_ne_embedPairB j i).symm

theorem embedUnpair_ne_embedPairA (i : Fin 6) (j : Fin 9) :
    embedUnpair k k' i ≠ embedPairA k k' j :=
  (embedPairA_ne_embedUnpair j i).symm

theorem embedBase_ne_embedPairA (i : Fin (k + 1)) (j : Fin 9) :
    embedBase k k' i ≠ embedPairA k k' j :=
  (embedPairA_ne_embedBase j i).symm

theorem embedStep_ne_embedPairA (i : Fin (k' + 1)) (j : Fin 9) :
    embedStep k k' i ≠ embedPairA k k' j :=
  (embedPairA_ne_embedStep j i).symm

theorem embedUnpair_ne_embedPairB (i : Fin 6) (j : Fin 9) :
    embedUnpair k k' i ≠ embedPairB k k' j :=
  (embedPairB_ne_embedUnpair j i).symm

theorem embedBase_ne_embedPairB (i : Fin (k + 1)) (j : Fin 9) :
    embedBase k k' i ≠ embedPairB k k' j :=
  (embedPairB_ne_embedBase j i).symm

theorem embedStep_ne_embedPairB (i : Fin (k' + 1)) (j : Fin 9) :
    embedStep k k' i ≠ embedPairB k k' j :=
  (embedPairB_ne_embedStep j i).symm

theorem embedBase_ne_embedUnpair (i : Fin (k + 1)) (j : Fin 6) :
    embedBase k k' i ≠ embedUnpair k k' j :=
  (embedUnpair_ne_embedBase j i).symm

theorem embedStep_ne_embedUnpair (i : Fin (k' + 1)) (j : Fin 6) :
    embedStep k k' i ≠ embedUnpair k k' j :=
  (embedUnpair_ne_embedStep j i).symm

theorem embedStep_ne_embedBase (i : Fin (k' + 1)) (j : Fin (k + 1)) :
    embedStep k k' i ≠ embedBase k k' j :=
  (embedBase_ne_embedStep j i).symm

/- Registering the separation theorems as *declarations* rather than passing them as
hypotheses is what makes them usable: `simp` decomposes a conjunction on registration, but
`simp_all` cannot decompose a local conjunction hypothesis into rewrite rules. The reversed
bundles above cover orientation. Kept file-local — this is arithmetic
about one layout, not a fact anyone else should be simplifying with. -/
attribute [local simp] precFixed_ne embedPairA_ne_fixed embedPairB_ne_fixed
  embedUnpair_ne_fixed embedBase_ne_fixed embedStep_ne_fixed
  embedPairA_ne_embedPairB embedPairA_ne_embedUnpair embedPairA_ne_embedBase
  embedPairA_ne_embedStep embedPairB_ne_embedUnpair embedPairB_ne_embedBase
  embedPairB_ne_embedStep embedUnpair_ne_embedBase embedUnpair_ne_embedStep
  embedBase_ne_embedStep
  precFixed_ne' embedPairA_ne_fixed' embedPairB_ne_fixed' embedUnpair_ne_fixed'
  embedBase_ne_fixed' embedStep_ne_fixed'
  embedPairB_ne_embedPairA embedUnpair_ne_embedPairA embedBase_ne_embedPairA
  embedStep_ne_embedPairA embedUnpair_ne_embedPairB embedBase_ne_embedPairB
  embedStep_ne_embedPairB embedBase_ne_embedUnpair embedStep_ne_embedUnpair
  embedStep_ne_embedBase

/-- The register file at a loop head. -/
def precLoopState (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc else 0

variable (P : Program (k + 1)) (Q : Program (k' + 1))

/-- `B1`: compute `Nat.pair k acc` in the inner block. -/
def precInner : Program (k + k' + 32) :=
  seq (copy (rK k k') (embedPairA k k' 0) (rTmp k k'))
    (seq (copy (rAcc k k') (embedPairA k k' 1) (rTmp k k'))
      (renameRegs (embedPairA k k') pairMachine))

/-- `B2`: compute `Nat.pair a` of that in the outer block. -/
def precOuter : Program (k + k' + 32) :=
  seq (copy (rA k k') (embedPairB k k' 0) (rTmp k k'))
    (seq (copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k'))
      (renameRegs (embedPairB k k') pairMachine))

/-- `B3`: hand the argument to the step callee and give both pairing blocks back clean. -/
def precSeedStep : Program (k + k' + 32) :=
  seq (copy (embedPairB k k' 2) (embedStep k k' 0) (rTmp k k'))
    (seq (clear (embedPairA k k' 0))
      (seq (clear (embedPairA k k' 1))
        (seq (clear (embedPairA k k' 2))
          (seq (clear (embedPairB k k' 0))
            (seq (clear (embedPairB k k' 1)) (clear (embedPairB k k' 2)))))))

/-- `B5`: replace the accumulator with the step callee's answer. -/
def precSaveAcc : Program (k + k' + 32) :=
  seq (clear (rAcc k k')) (move (embedStep k k' 0) (rAcc k k'))

/-- The whole turn body: the four total units around the one call. -/
def precBody : Program (k + k' + 32) :=
  seq (precInner (k := k) (k' := k'))
    (seq (precOuter (k := k) (k' := k'))
      (seq (precSeedStep (k := k) (k' := k'))
        (seq (renameRegs (embedStep k k') Q) (precSaveAcc (k := k) (k' := k')))))

/-- The loop: test the remaining count, run a turn, increment the index, jump back.

The `dec` at position `0` is the branch; there is no comparison and no stored target. The `inc`
at the end both counts and jumps back, so no jump gadget is needed either. -/
def precLoop : Program (k + k' + 32) :=
  [Instr.dec (rR k k') 1 ((precBody (k := k) (k' := k') Q).length + 2)] ++
    shiftJumps 1 (precBody (k := k) (k' := k') Q) ++ [Instr.inc (rK k k') 0]

theorem length_precLoop :
    (precLoop (k := k) (k' := k') Q).length = (precBody (k := k) (k' := k') Q).length + 2 := by
  simp [precLoop]

/-- After `B1`: the inner pairing done. -/
def precState2 (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 2 then Nat.pair idx acc else 0

/-- After `B2`: the outer pairing done. -/
def precState3 (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 2 then Nat.pair idx acc
    else if r = embedPairB k k' 0 then a
    else if r = embedPairB k k' 1 then Nat.pair idx acc
    else if r = embedPairB k k' 2 then Nat.pair a (Nat.pair idx acc) else 0

/-- After `B3`: the step callee seeded, both pairing blocks clean. -/
def precState4 (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedStep k k' 0 then Nat.pair a (Nat.pair idx acc) else 0

/-- After the call: the step callee's answer in its own input register. -/
def precState5 (a idx rem acc acc' : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedStep k k' 0 then acc' else 0

/-- The separation facts every body transition needs, in context. -/
theorem precFacts (k k' : ℕ) :
    ((0 : Fin (k + k' + 32)) ≠ rA k k' ∧ (0 : Fin (k + k' + 32)) ≠ rK k k' ∧
      (0 : Fin (k + k' + 32)) ≠ rR k k' ∧ (0 : Fin (k + k' + 32)) ≠ rAcc k k' ∧
      (0 : Fin (k + k' + 32)) ≠ rTmp k k') ∧
    (rA k k' ≠ rK k k' ∧ rA k k' ≠ rR k k' ∧ rA k k' ≠ rAcc k k' ∧ rA k k' ≠ rTmp k k') ∧
    (rK k k' ≠ rR k k' ∧ rK k k' ≠ rAcc k k' ∧ rK k k' ≠ rTmp k k') ∧
    (rR k k' ≠ rAcc k k' ∧ rR k k' ≠ rTmp k k') ∧ rAcc k k' ≠ rTmp k k' :=
  ⟨⟨precFixed_ne.1, precFixed_ne.2.1, precFixed_ne.2.2.1, precFixed_ne.2.2.2.1,
      precFixed_ne.2.2.2.2.1⟩,
    ⟨precFixed_ne.2.2.2.2.2.1, precFixed_ne.2.2.2.2.2.2.1, precFixed_ne.2.2.2.2.2.2.2.1,
      precFixed_ne.2.2.2.2.2.2.2.2.1⟩,
    ⟨precFixed_ne.2.2.2.2.2.2.2.2.2.1, precFixed_ne.2.2.2.2.2.2.2.2.2.2.1,
      precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.1, precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- After copying the index into the inner block's first target. -/
def precInnerA (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else 0

/-- After copying the accumulator into the inner block's second target. -/
def precInnerB (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 0 then idx else 0

/-- What `pairMachine` sees inside the inner block. Domain `Fin 9`, so `fin_cases` settles it and
no layout case split enters. -/
theorem precInnerB_comp_embedPairA (a idx rem acc : ℕ) :
    precInnerB (k := k) (k' := k') a idx rem acc ∘ embedPairA k k' =
      fun i => if i = 0 then idx else if i = 1 then acc else 0 := by
  have ha := fun j => (embedPairA_ne_fixed (k := k) (k' := k') j).2.1
  have hk := fun j => (embedPairA_ne_fixed (k := k) (k' := k') j).2.2.1
  have hr := fun j => (embedPairA_ne_fixed (k := k) (k' := k') j).2.2.2.1
  have hacc := fun j => (embedPairA_ne_fixed (k := k) (k' := k') j).2.2.2.2.1
  funext i
  fin_cases i <;>
    simp [precInnerB, embedPairA_injective.eq_iff, ha, hk, hr, hacc]

/-- Stage 1: the index reaches the inner block's first target. -/
theorem run_precInner_copyK (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (copy (rK k k') (embedPairA k k' 0) (rTmp k k'))
          ⟨0, precLoopState a idx rem acc⟩ m).pc <
        (copy (rK k k') (embedPairA k k' 0) (rTmp k k')).length) ∧
      run (copy (rK k k') (embedPairA k k' 0) (rTmp k k'))
        ⟨0, precLoopState a idx rem acc⟩ N =
        ⟨(copy (rK k k') (embedPairA k k' 0) (rTmp k k')).length,
          precInnerA a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := rK k k') (s := embedPairA k k' 0) (t := rTmp k k')
      (by simp) (by simp) (by simp)
      (precLoopState (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precLoopState, precInnerA, embedPairA_injective.eq_iff]

/-- Stage 2: the accumulator reaches the second target. -/
theorem run_precInner_copyAcc (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (copy (rAcc k k') (embedPairA k k' 1) (rTmp k k'))
          ⟨0, precInnerA a idx rem acc⟩ m).pc <
        (copy (rAcc k k') (embedPairA k k' 1) (rTmp k k')).length) ∧
      run (copy (rAcc k k') (embedPairA k k' 1) (rTmp k k'))
        ⟨0, precInnerA a idx rem acc⟩ N =
        ⟨(copy (rAcc k k') (embedPairA k k' 1) (rTmp k k')).length,
          precInnerB a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := rAcc k k') (s := embedPairA k k' 1) (t := rTmp k k')
      (by simp) (by simp) (by simp)
      (precInnerA (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precInnerA, precInnerB, embedPairA_injective.eq_iff]

/-- Stage 3: the block call. Its argument is `precInnerB`, a name — which is the point of having
named the interior at all. -/
theorem run_precInner_pair (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (renameRegs (embedPairA k k') pairMachine)
          ⟨0, precInnerB a idx rem acc⟩ m).pc <
        (renameRegs (embedPairA k k') pairMachine).length) ∧
      run (renameRegs (embedPairA k k') pairMachine) ⟨0, precInnerB a idx rem acc⟩ N =
        ⟨(renameRegs (embedPairA k k') pairMachine).length, precState2 a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    (realises_pairMachine.renameRegs_blockState embedPairA_injective)
      (precInnerB (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_apply embedPairA_injective, precInnerB_comp_embedPairA]
    simp only [precState2]
    fin_cases i <;> simp [embedPairA_injective.eq_iff]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precInnerB, precState2]

/-- `B1`, the three stages spliced. -/
theorem run_precInner (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (precInner (k := k) (k' := k'))
          ⟨0, precLoopState a idx rem acc⟩ m).pc < (precInner (k := k) (k' := k')).length) ∧
      run (precInner (k := k) (k' := k')) ⟨0, precLoopState a idx rem acc⟩ N =
        ⟨(precInner (k := k) (k' := k')).length, precState2 a idx rem acc⟩ := by
  rw [precInner]
  obtain ⟨N1, i1, e1⟩ := run_precInner_copyK (k := k) (k' := k') a idx rem acc
  obtain ⟨N2, i2, e2⟩ := run_precInner_copyAcc (k := k) (k' := k') a idx rem acc
  obtain ⟨N3, i3, e3⟩ := run_precInner_pair (k := k) (k' := k') a idx rem acc
  obtain ⟨j23, f23⟩ := join_exit i2 e2 i3 e3
  exact ⟨N1 + (N2 + N3), join_exit i1 e1 j23 f23⟩

/-- After copying the parameter into the outer block's first target. -/
def precOuterA (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedPairB k k' 0 then a
    else if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 2 then Nat.pair idx acc else 0

/-- After copying the inner pairing's result into the outer block's second target. -/
def precOuterB (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedPairB k k' 1 then Nat.pair idx acc
    else if r = embedPairB k k' 0 then a
    else if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 2 then Nat.pair idx acc else 0

/-- What `pairMachine` sees inside the outer block. -/
theorem precOuterB_comp_embedPairB (a idx rem acc : ℕ) :
    precOuterB (k := k) (k' := k') a idx rem acc ∘ embedPairB k k' =
      fun i => if i = 0 then a else if i = 1 then Nat.pair idx acc else 0 := by
  funext i
  fin_cases i <;> simp [precOuterB, embedPairB_injective.eq_iff]

/-- Stage 1: the parameter reaches the outer block's first target. -/
theorem run_precOuter_copyA (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (copy (rA k k') (embedPairB k k' 0) (rTmp k k'))
          ⟨0, precState2 a idx rem acc⟩ m).pc <
        (copy (rA k k') (embedPairB k k' 0) (rTmp k k')).length) ∧
      run (copy (rA k k') (embedPairB k k' 0) (rTmp k k'))
        ⟨0, precState2 a idx rem acc⟩ N =
        ⟨(copy (rA k k') (embedPairB k k' 0) (rTmp k k')).length,
          precOuterA a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := rA k k') (s := embedPairB k k' 0) (t := rTmp k k')
      (by simp) (by simp) (by simp) (precState2 (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precState2, precOuterA, embedPairA_injective.eq_iff, embedPairB_injective.eq_iff]

/-- Stage 2: the inner result reaches the second target. -/
theorem run_precOuter_copyInner (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k'))
          ⟨0, precOuterA a idx rem acc⟩ m).pc <
        (copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k')).length) ∧
      run (copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k'))
        ⟨0, precOuterA a idx rem acc⟩ N =
        ⟨(copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k')).length,
          precOuterB a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := embedPairA k k' 2) (s := embedPairB k k' 1) (t := rTmp k k')
      (by simp) (by simp) (by simp) (precOuterA (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precOuterA, precOuterB, embedPairA_injective.eq_iff, embedPairB_injective.eq_iff]

/-- Stage 3: the block call. -/
theorem run_precOuter_pair (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (renameRegs (embedPairB k k') pairMachine)
          ⟨0, precOuterB a idx rem acc⟩ m).pc <
        (renameRegs (embedPairB k k') pairMachine).length) ∧
      run (renameRegs (embedPairB k k') pairMachine) ⟨0, precOuterB a idx rem acc⟩ N =
        ⟨(renameRegs (embedPairB k k') pairMachine).length, precState3 a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    (realises_pairMachine.renameRegs_blockState embedPairB_injective)
      (precOuterB (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precOuterB, precState3, embedPairA_injective.eq_iff]
  · rw [blockState_apply embedPairB_injective, precOuterB_comp_embedPairB]
    simp only [precState3]
    fin_cases i <;> simp [embedPairB_injective.eq_iff]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [precOuterB, precState3]

/-- `B2`, the three stages spliced. -/
theorem run_precOuter (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (precOuter (k := k) (k' := k'))
          ⟨0, precState2 a idx rem acc⟩ m).pc < (precOuter (k := k) (k' := k')).length) ∧
      run (precOuter (k := k) (k' := k')) ⟨0, precState2 a idx rem acc⟩ N =
        ⟨(precOuter (k := k) (k' := k')).length, precState3 a idx rem acc⟩ := by
  rw [precOuter]
  obtain ⟨N1, i1, e1⟩ := run_precOuter_copyA (k := k) (k' := k') a idx rem acc
  obtain ⟨N2, i2, e2⟩ := run_precOuter_copyInner (k := k) (k' := k') a idx rem acc
  obtain ⟨N3, i3, e3⟩ := run_precOuter_pair (k := k) (k' := k') a idx rem acc
  obtain ⟨j23, f23⟩ := join_exit i2 e2 i3 e3
  exact ⟨N1 + (N2 + N3), join_exit i1 e1 j23 f23⟩

/-- `B3`: the argument reaches the step callee and both pairing blocks come back clean. -/
theorem run_precSeedStep (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (precSeedStep (k := k) (k' := k'))
          ⟨0, precState3 a idx rem acc⟩ m).pc <
        (precSeedStep (k := k) (k' := k')).length) ∧
      run (precSeedStep (k := k) (k' := k')) ⟨0, precState3 a idx rem acc⟩ N =
        ⟨(precSeedStep (k := k) (k' := k')).length, precState4 a idx rem acc⟩ := by
  rw [precSeedStep]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_copy (r := embedPairB k k' 2) (s := embedStep k k' 0) (t := rTmp k k')
        (by simp) (by simp) (by simp)).seq
      ((realises_clear (embedPairA k k' 0)).seq
        ((realises_clear (embedPairA k k' 1)).seq
          ((realises_clear (embedPairA k k' 2)).seq
            ((realises_clear (embedPairB k k' 0)).seq
              ((realises_clear (embedPairB k k' 1)).seq
                (realises_clear (embedPairB k k' 2))))))))
      (precState3 (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  have sset : ∀ i : Fin (k' + 1), i ≠ 0 → precState4 (k := k) (k' := k') a idx rem acc
      (embedStep k k' i) = 0 := by
    intro i hi
    simp [precState4, embedStep_injective.eq_iff, hi]
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · fin_cases i <;>
      simp [precState3, precState4, embedPairA_injective.eq_iff]
  · fin_cases i <;>
      simp [precState3, precState4, embedPairB_injective.eq_iff]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · by_cases hi : i = 0
    · subst hi; simp [precState3, precState4, embedPairB_injective.eq_iff]
    · simp [precState3, precState4, embedStep_injective.eq_iff, hi]

/-- The call's exit, as one register file. -/
theorem callState_precState4 (a idx rem acc acc' : ℕ) :
    callState (embedStep k k') (precState4 (k := k) (k' := k') a idx rem acc) acc' =
      precState5 a idx rem acc acc' := by
  classical
  funext r
  by_cases hrng : ∃ j, r = embedStep k k' j
  · obtain ⟨j, rfl⟩ := hrng
    rw [callState_apply embedStep_injective]
    by_cases hj : j = 0
    · subst hj; simp [precState5]
    · rw [unaryConfig_of_ne hj]
      simp [precState5, embedStep_injective.eq_iff, hj]
  · push_neg at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp [precState4, precState5, hrng 0]

/-- `B5`: the callee's answer becomes the accumulator, and the loop head is restored. -/
theorem run_precSaveAcc (a idx rem acc acc' : ℕ) :
    ∃ N, (∀ m < N, (run (precSaveAcc (k := k) (k' := k'))
          ⟨0, precState5 a idx rem acc acc'⟩ m).pc <
        (precSaveAcc (k := k) (k' := k')).length) ∧
      run (precSaveAcc (k := k) (k' := k')) ⟨0, precState5 a idx rem acc acc'⟩ N =
        ⟨(precSaveAcc (k := k) (k' := k')).length, precLoopState a idx rem acc'⟩ := by
  rw [precSaveAcc]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_clear (rAcc k k')).seq
      (realises_move (r := embedStep k k' 0) (s := rAcc k k') (by simp)))
      (precState5 (k := k) (k' := k') a idx rem acc acc')
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · by_cases hi : i = 0
    · subst hi; simp [precLoopState]
    · simp [precState5, precLoopState, embedStep_injective.eq_iff, hi]

theorem run_precBody {g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g)
    (a idx rem acc acc' : ℕ) (hacc' : acc' ∈ g (Nat.pair a (Nat.pair idx acc))) :
    ∃ N, (∀ m < N, (run (precBody (k := k) (k' := k') Q)
          ⟨0, precLoopState a idx rem acc⟩ m).pc < (precBody (k := k) (k' := k') Q).length) ∧
      run (precBody (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ N =
        ⟨(precBody (k := k) (k' := k') Q).length, precLoopState a idx rem acc'⟩ := by
  rw [precBody]
  obtain ⟨N1, i1, e1⟩ := run_precInner (k := k) (k' := k') a idx rem acc
  obtain ⟨N2, i2, e2⟩ := run_precOuter (k := k) (k' := k') a idx rem acc
  obtain ⟨N3, i3, e3⟩ := run_precSeedStep (k := k) (k' := k') a idx rem acc
  obtain ⟨N4, i4, e4⟩ :=
    hg.call_exit embedStep_injective (regs := precState4 (k := k) (k' := k') a idx rem acc)
      (by simp [precState4])
      (fun j hj => by simp [precState4, embedStep_injective.eq_iff, hj]) hacc'
  rw [callState_precState4] at e4
  obtain ⟨N5, i5, e5⟩ := run_precSaveAcc (k := k) (k' := k') a idx rem acc acc'
  obtain ⟨j45, f45⟩ := join_exit i4 e4 i5 e5
  obtain ⟨j345, f345⟩ := join_exit i3 e3 j45 f45
  obtain ⟨j2345, f2345⟩ := join_exit i2 e2 j345 f345
  exact ⟨N1 + (N2 + (N3 + (N4 + N5))), join_exit i1 e1 j2345 f2345⟩

private theorem getElem?_precTest :
    (precLoop (k := k) (k' := k') Q)[0]? =
      some (Instr.dec (rR k k') 1 ((precBody (k := k) (k' := k') Q).length + 2)) := rfl

private theorem getElem?_precInc :
    (precLoop (k := k) (k' := k') Q)[(precBody (k := k) (k' := k') Q).length + 1]? =
      some (Instr.inc (rK k k') 0) := by
  rw [precLoop, List.getElem?_append_right (by simp)]
  simp only [List.length_append, List.length_cons, List.length_nil, length_shiftJumps]
  rw [show (precBody (k := k) (k' := k') Q).length + 1 -
    (0 + 1 + (precBody (k := k) (k' := k') Q).length) = 0 by omega]
  rfl

/-- **Zero exit.** With nothing left to do the branch leaves the loop at once. -/
theorem run_precTurn_zero (a idx acc : ℕ) :
    ∃ N, (∀ m < N, (run (precLoop (k := k) (k' := k') Q)
          ⟨0, precLoopState a idx 0 acc⟩ m).pc < (precLoop (k := k) (k' := k') Q).length) ∧
      run (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx 0 acc⟩ N =
        ⟨(precLoop (k := k) (k' := k') Q).length, precLoopState a idx 0 acc⟩ := by
  refine ⟨1, fun m hm => ?_, ?_⟩
  · rw [show m = 0 by omega, run_zero, length_precLoop]
    exact show 0 < (precBody (k := k) (k' := k') Q).length + 2 by omega
  · rw [run_one, step_dec_zero (getElem?_precTest Q) (by simp [precLoopState]), length_precLoop]

/-- **Positive turn.** Decrement, run the body, count the index, jump back. -/
theorem run_precTurn_succ {g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g)
    (a idx rem acc acc' : ℕ) (hacc' : acc' ∈ g (Nat.pair a (Nat.pair idx acc))) :
    ∃ N, (∀ m < N, (run (precLoop (k := k) (k' := k') Q)
          ⟨0, precLoopState a idx (rem + 1) acc⟩ m).pc <
        (precLoop (k := k) (k' := k') Q).length) ∧
      run (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx (rem + 1) acc⟩ N =
        ⟨0, precLoopState a (idx + 1) rem acc'⟩ := by
  obtain ⟨N, hin, hex⟩ := run_precBody (k := k) (k' := k') Q hg a idx rem acc acc' hacc'
  have hstep : step (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx (rem + 1) acc⟩ =
      ⟨1, precLoopState a idx rem acc⟩ := by
    rw [step_dec_pos (getElem?_precTest Q) (by simp [precLoopState])]
    refine congrArg _ (funext fun r => ?_)
    rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [precLoopState]
  have hmid : ∀ m ≤ N, run (precLoop (k := k) (k' := k') Q) ⟨1, precLoopState a idx rem acc⟩ m =
      ⟨(run (precBody (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ m).pc + 1,
        (run (precBody (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ m).regs⟩ :=
    fun m hm => run_middle (A := [Instr.dec (rR k k') 1
      ((precBody (k := k) (k' := k') Q).length + 2)])
      (C := [Instr.inc (rK k k') 0]) hin m hm
  have hbody : run (precLoop (k := k) (k' := k') Q) ⟨1, precLoopState a idx rem acc⟩ N =
      ⟨(precBody (k := k) (k' := k') Q).length + 1, precLoopState a idx rem acc'⟩ := by
    rw [hmid N (Nat.le_refl _), hex]
  refine ⟨N + 2, fun m hm => ?_, ?_⟩
  · rcases (show m = 0 ∨ (1 ≤ m ∧ m ≤ N) ∨ m = N + 1 by omega) with rfl | ⟨hm1, hm2⟩ | rfl
    · rw [run_zero, length_precLoop]
      exact show 0 < (precBody (k := k) (k' := k') Q).length + 2 by omega
    · rw [show m = 1 + (m - 1) by omega, run_add, run_one, hstep, hmid (m - 1) (by omega),
        length_precLoop]
      have := hin (m - 1) (by omega)
      exact show (run (precBody (k := k) (k' := k') Q)
        ⟨0, precLoopState a idx rem acc⟩ (m - 1)).pc + 1 <
        (precBody (k := k) (k' := k') Q).length + 2 by omega
    · rw [show N + 1 = 1 + N by omega, run_add, run_one, hstep, hbody, length_precLoop]
      exact show (precBody (k := k) (k' := k') Q).length + 1 <
        (precBody (k := k) (k' := k') Q).length + 2 by omega
  · rw [show N + 2 = 1 + N + 1 by omega, run_add, run_add, run_one, run_one, hstep, hbody,
      step_inc (getElem?_precInc Q)]
    refine congrArg _ (funext fun r => ?_)
    rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [precLoopState]

/-- A halting run through a relocated middle segment forces that segment to halt. Kept local
until a second controller wants it. -/
private theorem halts_middle {A B C : Program (k + k' + 32)} {regs : Fin (k + k' + 32) → ℕ}
    (h : Halts (A ++ shiftJumps A.length B ++ C) ⟨0 + A.length, regs⟩) : Halts B ⟨0, regs⟩ := by
  by_contra hn
  simp only [Halts, not_exists] at hn
  have hlt : ∀ m, (run B ⟨0, regs⟩ m).pc < B.length := fun m => Nat.lt_of_not_le (hn m)
  obtain ⟨M, hM⟩ := h
  rw [run_middle (n := M) (fun j _ => hlt j) M (Nat.le_refl _)] at hM
  have hle : (A ++ shiftJumps A.length B ++ C).length ≤ (run B ⟨0, regs⟩ M).pc + A.length := hM
  simp only [List.length_append, length_shiftJumps] at hle
  have := hlt M
  omega

/-- **Halting inversion.** A turn halts exactly when the step call converges and the next loop
head halts. -/
theorem precTurn_halts_iff {g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g)
    (a idx rem acc : ℕ) :
    Halts (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx (rem + 1) acc⟩ ↔
      ∃ acc' ∈ g (Nat.pair a (Nat.pair idx acc)),
        Halts (precLoop (k := k) (k' := k') Q)
          ⟨0, precLoopState a (idx + 1) rem acc'⟩ := by
  constructor
  · intro hh
    -- the branch fires, so the run continues into the body
    have hstep : step (precLoop (k := k) (k' := k') Q)
        ⟨0, precLoopState a idx (rem + 1) acc⟩ = ⟨1, precLoopState a idx rem acc⟩ := by
      rw [step_dec_pos (getElem?_precTest Q) (by simp [precLoopState])]
      refine congrArg _ (funext fun r => ?_)
      rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
        ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        simp [precLoopState]
    have hnh : ¬ Halted (precLoop (k := k) (k' := k') Q)
        ⟨0, precLoopState a idx (rem + 1) acc⟩ := by
      intro hc
      have hle : (precLoop (k := k) (k' := k') Q).length ≤ 0 := hc
      rw [length_precLoop] at hle
      omega
    have h1 : Halts (precLoop (k := k) (k' := k') Q) ⟨1, precLoopState a idx rem acc⟩ := by
      rw [← hstep]
      exact (halts_iff_step.mp hh).resolve_left hnh
    -- and the body itself must halt
    have hbody : Halts (precBody (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ :=
      halts_middle (A := [Instr.dec (rR k k') 1 ((precBody (k := k) (k' := k') Q).length + 2)])
        (C := [Instr.inc (rK k k') 0]) h1
    -- peel the three total prefixes, then read off the call
    rw [precBody] at hbody
    obtain ⟨N1, i1, e1⟩ := run_precInner (k := k) (k' := k') a idx rem acc
    have hb1 := (halts_append_of_exits i1 (by rw [e1])).mp hbody
    rw [show (run (precInner (k := k) (k' := k')) ⟨0, precLoopState a idx rem acc⟩ N1).regs =
      precState2 a idx rem acc from by rw [e1]] at hb1
    obtain ⟨N2, i2, e2⟩ := run_precOuter (k := k) (k' := k') a idx rem acc
    have hb2 := (halts_append_of_exits i2 (by rw [e2])).mp hb1
    rw [show (run (precOuter (k := k) (k' := k')) ⟨0, precState2 a idx rem acc⟩ N2).regs =
      precState3 a idx rem acc from by rw [e2]] at hb2
    obtain ⟨N3, i3, e3⟩ := run_precSeedStep (k := k) (k' := k') a idx rem acc
    have hb3 := (halts_append_of_exits i3 (by rw [e3])).mp hb2
    rw [show (run (precSeedStep (k := k) (k' := k')) ⟨0, precState3 a idx rem acc⟩ N3).regs =
      precState4 a idx rem acc from by rw [e3]] at hb3
    have hdom := (hg.call_halts_iff embedStep_injective
      (regs := precState4 (k := k) (k' := k') a idx rem acc)
      (x := Nat.pair a (Nat.pair idx acc)) (by simp [precState4])
      (fun j hj => by simp [precState4, embedStep_injective.eq_iff, hj])).mp
      (halts_prefix_of_halts_append hb3)
    refine ⟨_, Part.get_mem hdom, ?_⟩
    -- replay the exact turn and transfer what is left of the halting run
    obtain ⟨N, hin, hex⟩ := run_precTurn_succ (k := k) (k' := k') Q hg a idx rem acc _
      (Part.get_mem hdom)
    obtain ⟨M, hM⟩ := hh
    have hMN : N ≤ M := by
      by_contra hlt
      exact absurd hM (Nat.not_le.mpr (hin M (Nat.not_le.mp hlt)))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
    rw [run_add, hex] at hM
    exact ⟨d, hM⟩
  · rintro ⟨acc', hacc', hnext⟩
    obtain ⟨N, hin, hex⟩ := run_precTurn_succ (k := k) (k' := k') Q hg a idx rem acc acc' hacc'
    obtain ⟨M, hM⟩ := hnext
    exact ⟨N + M, by rw [run_add, hex]; exact hM⟩

/-- **Segment completeness.** The trailing `tail` is what makes the induction line up: the
inductive step runs the hypothesis at `tail + 1` and then appends one turn. -/
theorem run_precTurns {f g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g) (a : ℕ) :
    ∀ q idx acc tail out, acc ∈ precSem f g a idx → out ∈ precSem f g a (idx + q) →
      ∃ N, (∀ m < N, (run (precLoop (k := k) (k' := k') Q)
            ⟨0, precLoopState a idx (q + tail) acc⟩ m).pc <
          (precLoop (k := k) (k' := k') Q).length) ∧
        run (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx (q + tail) acc⟩ N =
          ⟨0, precLoopState a (idx + q) tail out⟩ := by
  intro q
  induction q with
  | zero =>
    intro idx acc tail out hacc hout
    rw [Nat.add_zero] at hout
    obtain rfl : out = acc := Part.mem_unique hout hacc
    refine ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m), ?_⟩
    rw [run_zero, show (0 : ℕ) + tail = tail from Nat.zero_add tail,
      show idx + 0 = idx from Nat.add_zero idx]
  | succ q ih =>
    intro idx acc tail out hacc hout
    rw [show idx + (q + 1) = idx + q + 1 by omega] at hout
    obtain ⟨mid, hmid, hstep⟩ := mem_precSem_succ.mp hout
    obtain ⟨N1, i1, e1⟩ := ih idx acc (tail + 1) mid hacc hmid
    obtain ⟨N2, i2, e2⟩ :=
      run_precTurn_succ (k := k) (k' := k') Q hg a (idx + q) tail mid out hstep
    rw [show q + 1 + tail = q + (tail + 1) by omega]
    rw [show idx + (q + 1) = idx + q + 1 by omega]
    exact ⟨N1 + N2, run_segment_trans i1 e1 i2 e2⟩

/-- **The loop's exact exit**, from the initial head to the program's end. -/
theorem run_precLoop {f g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g) (a acc out rem : ℕ)
    (hacc : acc ∈ precSem f g a 0) (hout : out ∈ precSem f g a rem) :
    ∃ N, (∀ m < N, (run (precLoop (k := k) (k' := k') Q)
          ⟨0, precLoopState a 0 rem acc⟩ m).pc < (precLoop (k := k) (k' := k') Q).length) ∧
      run (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a 0 rem acc⟩ N =
        ⟨(precLoop (k := k) (k' := k') Q).length, precLoopState a rem 0 out⟩ := by
  obtain ⟨N1, i1, e1⟩ :=
    run_precTurns (k := k) (k' := k') Q hg a rem 0 acc 0 out hacc (by simpa using hout)
  rw [show rem + 0 = rem from Nat.add_zero rem] at e1 i1
  rw [show 0 + rem = rem from Nat.zero_add rem] at e1
  obtain ⟨N2, i2, e2⟩ := run_precTurn_zero (k := k) (k' := k') Q a rem out
  exact ⟨N1 + N2, run_segment_trans i1 e1 i2 e2⟩

/-- **Soundness.** A halting loop delivers a value of the recurrence at the final stage. -/
theorem precLoop_halts_mem {f g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g) (a : ℕ) :
    ∀ rem idx acc, acc ∈ precSem f g a idx →
      Halts (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ →
      ∃ out, out ∈ precSem f g a (idx + rem) := by
  intro rem
  induction rem with
  | zero => intro idx acc hacc _; exact ⟨acc, by simpa using hacc⟩
  | succ rem ih =>
    intro idx acc hacc hh
    obtain ⟨acc', hacc', hnext⟩ := (precTurn_halts_iff (k := k) (k' := k') Q hg a idx rem acc).mp hh
    obtain ⟨out, hout⟩ := ih (idx + 1) acc' (mem_precSem_step hacc hacc') hnext
    exact ⟨out, by rw [show idx + (rem + 1) = idx + 1 + rem by omega]; exact hout⟩

/-- **Halting is convergence at the final stage.** -/
theorem precLoop_halts_iff {f g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g) (a acc rem : ℕ)
    (hacc : acc ∈ precSem f g a 0) :
    Halts (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a 0 rem acc⟩ ↔
      (precSem f g a rem).Dom := by
  constructor
  · intro hh
    obtain ⟨out, hout⟩ := precLoop_halts_mem (k := k) (k' := k') Q hg a rem 0 acc hacc hh
    rw [Nat.zero_add] at hout
    exact Part.dom_iff_mem.mpr ⟨out, hout⟩
  · intro hd
    obtain ⟨N, _, hex⟩ :=
      run_precLoop (k := k) (k' := k') Q hg a acc ((precSem f g a rem).get hd) rem hacc
        (Part.get_mem hd)
    exact ⟨N, by rw [hex]; exact Nat.le_refl _⟩

/-- Put the input where `unpairLoop` will read it, then split it. -/
def precSplit : Program (k + k' + 32) :=
  seq (copy 0 (embedUnpair k k' 0) (rTmp k k'))
    (renameRegs (embedUnpair k k') unpairLoop)

/-- Move the two components into their registers and seed the base callee. -/
def precSeedBase : Program (k + k' + 32) :=
  seq (move (embedUnpair k k' 1) (rA k k'))
    (seq (move (embedUnpair k k' 2) (rR k k'))
      (copy (rA k k') (embedBase k k' 0) (rTmp k k')))

/-- Take the base answer as the initial accumulator and clear the input register. -/
def precSaveBase : Program (k + k' + 32) :=
  seq (move (embedBase k k' 0) (rAcc k k')) (clear 0)

/-- Discard the loop's bookkeeping and return the accumulator. -/
def precFinish : Program (k + k' + 32) :=
  seq (clear (rA k k'))
    (seq (clear (rK k k')) (seq (clear (rR k k')) (move (rAcc k k') 0)))

/-- The whole controller. -/
def precController : Program (k + k' + 32) :=
  seq (precSplit (k := k) (k' := k'))
    (seq (precSeedBase (k := k) (k' := k'))
      (seq (renameRegs (embedBase k k') P)
        (seq (precSaveBase (k := k) (k' := k'))
          (seq (precLoop (k := k) (k' := k') Q) (precFinish (k := k) (k' := k'))))))

/-- After the input has been copied to the unpairing block. -/
def precCtlA (x : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedUnpair k k' 0 then x else if r = 0 then x else 0

/-- After unpairing: the two components still inside the block. -/
def precCtlB (x : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedUnpair k k' 1 then x.unpair.1
    else if r = embedUnpair k k' 2 then x.unpair.2
    else if r = 0 then x else 0

/-- After the components are moved out and the base callee is seeded. -/
def precCtlC (x : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedBase k k' 0 then x.unpair.1
    else if r = rA k k' then x.unpair.1 else if r = rR k k' then x.unpair.2
    else if r = 0 then x else 0

/-- After the base call. -/
def precCtlD (x acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedBase k k' 0 then acc
    else if r = rA k k' then x.unpair.1 else if r = rR k k' then x.unpair.2
    else if r = 0 then x else 0

theorem run_precSplit (x : ℕ) :
    ∃ N, (∀ m < N, (run (precSplit (k := k) (k' := k'))
          ⟨0, unaryConfig (k + k' + 31) x⟩ m).pc < (precSplit (k := k) (k' := k')).length) ∧
      run (precSplit (k := k) (k' := k')) ⟨0, unaryConfig (k + k' + 31) x⟩ N =
        ⟨(precSplit (k := k) (k' := k')).length, precCtlB x⟩ := by
  rw [precSplit]
  obtain ⟨N1, i1, e1⟩ :=
    realises_copy (r := (0 : Fin (k + k' + 32))) (s := embedUnpair k k' 0) (t := rTmp k k')
      (by simp) (by simp) (by simp) (unaryConfig (k + k' + 31) x)
  have e1' : run (copy 0 (embedUnpair k k' 0) (rTmp k k'))
      ⟨0, unaryConfig (k + k' + 31) x⟩ N1 =
      ⟨(copy 0 (embedUnpair k k' 0) (rTmp k k')).length, precCtlA x⟩ := by
    rw [e1]
    refine congrArg _ (funext fun r => ?_)
    rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [unaryConfig, precCtlA, embedUnpair_injective.eq_iff]
  obtain ⟨N2, hu2, hu3⟩ := run_unpairLoop x
  obtain ⟨i2, e2⟩ :=
    run_renameRegs_of_exit embedUnpair_injective hu2 hu3
      (regs := precCtlA (k := k) (k' := k') x)
      (fun i => by
        rcases (show i = 0 ∨ i ≠ 0 by tauto) with rfl | hi
        · simp [precCtlA, unaryConfig]
        · simp [precCtlA, unaryConfig, embedUnpair_injective.eq_iff, hi])
  have e2' : run (renameRegs (embedUnpair k k') unpairLoop) ⟨0, precCtlA x⟩ N2 =
      ⟨(renameRegs (embedUnpair k k') unpairLoop).length, precCtlB x⟩ := by
    rw [e2]
    refine congrArg _ (funext fun r => ?_)
    rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.2.1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.2.2.1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.2.2.2.1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.2.2.2.2 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨j, hj⟩; exact (embedPairA_ne_embedUnpair i j).symm hj)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨j, hj⟩; exact (embedPairB_ne_embedUnpair i j).symm hj)]
      simp [precCtlA, precCtlB]
    · rw [embedUnpair_injective.extend_apply]
      simp only [precCtlB]
      fin_cases i <;> simp [embedUnpair_injective.eq_iff]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨j, hj⟩; exact (embedUnpair_ne_embedBase j i) hj)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨j, hj⟩; exact (embedUnpair_ne_embedStep j i) hj)]
      simp [precCtlA, precCtlB]
  exact ⟨N1 + N2, join_exit i1 e1' i2 e2'⟩

theorem run_precSeedBase (x : ℕ) :
    ∃ N, (∀ m < N, (run (precSeedBase (k := k) (k' := k')) ⟨0, precCtlB x⟩ m).pc <
        (precSeedBase (k := k) (k' := k')).length) ∧
      run (precSeedBase (k := k) (k' := k')) ⟨0, precCtlB x⟩ N =
        ⟨(precSeedBase (k := k) (k' := k')).length, precCtlC x⟩ := by
  rw [precSeedBase]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move (r := embedUnpair k k' 1) (s := rA k k') (by simp)).seq
      ((realises_move (r := embedUnpair k k' 2) (s := rR k k') (by simp)).seq
        (realises_copy (r := rA k k') (s := embedBase k k' 0) (t := rTmp k k')
          (by simp) (by simp) (by simp)))) (precCtlB (k := k) (k' := k') x)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [precCtlB, precCtlC]
  · simp [precCtlB, precCtlC]
  · simp [precCtlB, precCtlC]
  · simp [precCtlB, precCtlC, embedUnpair_injective.eq_iff]
  · simp [precCtlB, precCtlC]
  · simp [precCtlC]
  · simp [precCtlB, precCtlC]
  · simp [precCtlB, precCtlC]
  · fin_cases i <;> simp [precCtlB, precCtlC, embedUnpair_injective.eq_iff]
  · by_cases hi : i = 0
    · subst hi; simp [precCtlB, precCtlC]
    · simp [precCtlB, precCtlC, embedBase_injective.eq_iff, hi]
  · simp [precCtlB, precCtlC]

theorem callState_precCtlC (x acc : ℕ) :
    callState (embedBase k k') (precCtlC (k := k) (k' := k') x) acc = precCtlD x acc := by
  classical
  funext r
  by_cases hrng : ∃ i, r = embedBase k k' i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply embedBase_injective]
    by_cases hi : i = 0
    · subst hi; simp [precCtlD]
    · rw [unaryConfig_of_ne hi]
      simp [precCtlD, embedBase_injective.eq_iff, hi]
  · push_neg at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp [precCtlC, precCtlD, hrng 0]

theorem run_precSaveBase (x acc : ℕ) :
    ∃ N, (∀ m < N, (run (precSaveBase (k := k) (k' := k')) ⟨0, precCtlD x acc⟩ m).pc <
        (precSaveBase (k := k) (k' := k')).length) ∧
      run (precSaveBase (k := k) (k' := k')) ⟨0, precCtlD x acc⟩ N =
        ⟨(precSaveBase (k := k) (k' := k')).length,
          precLoopState x.unpair.1 0 x.unpair.2 acc⟩ := by
  rw [precSaveBase]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move (r := embedBase k k' 0) (s := rAcc k k') (by simp)).seq
      (realises_clear (0 : Fin (k + k' + 32)))) (precCtlD (k := k) (k' := k') x acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · by_cases hi : i = 0
    · subst hi; simp [precCtlD, precLoopState]
    · simp [precCtlD, precLoopState, embedBase_injective.eq_iff, hi]
  · simp [precCtlD, precLoopState]

theorem run_precFinish (a n out : ℕ) :
    ∃ N, (∀ m < N, (run (precFinish (k := k) (k' := k'))
          ⟨0, precLoopState a n 0 out⟩ m).pc < (precFinish (k := k) (k' := k')).length) ∧
      run (precFinish (k := k) (k' := k')) ⟨0, precLoopState a n 0 out⟩ N =
        ⟨(precFinish (k := k) (k' := k')).length, unaryConfig (k + k' + 31) out⟩ := by
  rw [precFinish]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_clear (rA k k')).seq
      ((realises_clear (rK k k')).seq
        ((realises_clear (rR k k')).seq
          (realises_move (r := rAcc k k') (s := (0 : Fin (k + k' + 32))) (by simp)))))
      (precLoopState (k := k) (k' := k') a n 0 out)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precLoopState, unaryConfig]

theorem CleanPartComputesUnary.prec {f g : ℕ →. ℕ} (hf : CleanPartComputesUnary P f)
    (hg : CleanPartComputesUnary Q g) :
    CleanPartComputesUnary (precController (k := k) (k' := k') P Q)
      fun x => precSem f g x.unpair.1 x.unpair.2 := by
  intro x
  have hclean : ∀ i, i ≠ 0 → precCtlC (k := k) (k' := k') x (embedBase k k' i) = 0 :=
    fun i hi => by simp [precCtlC, embedBase_injective.eq_iff, hi]
  have hseed : precCtlC (k := k) (k' := k') x (embedBase k k' 0) = x.unpair.1 := by simp [precCtlC]
  refine ⟨fun y hy => ?_, fun hh => ?_⟩
  · obtain ⟨acc, hacc⟩ := mem_precSem_base hy
    obtain ⟨N1, i1, e1⟩ := run_precSplit (k := k) (k' := k') x
    obtain ⟨N2, i2, e2⟩ := run_precSeedBase (k := k) (k' := k') x
    obtain ⟨N3, i3, e3⟩ := hf.call_exit embedBase_injective hseed hclean hacc
    rw [callState_precCtlC] at e3
    obtain ⟨N4, i4, e4⟩ := run_precSaveBase (k := k) (k' := k') x acc
    obtain ⟨N5, i5, e5⟩ :=
      run_precLoop (k := k) (k' := k') Q hg x.unpair.1 acc y x.unpair.2 hacc hy
    obtain ⟨N6, i6, e6⟩ := run_precFinish (k := k) (k' := k') x.unpair.1 x.unpair.2 y
    obtain ⟨j56, f56⟩ := join_exit i5 e5 i6 e6
    obtain ⟨j456, f456⟩ := join_exit i4 e4 j56 f56
    obtain ⟨j3456, f3456⟩ := join_exit i3 e3 j456 f456
    obtain ⟨j23456, f23456⟩ := join_exit i2 e2 j3456 f3456
    exact ⟨N1 + (N2 + (N3 + (N4 + (N5 + N6)))), join_exit i1 e1 j23456 f23456⟩
  · obtain ⟨N1, i1, e1⟩ := run_precSplit (k := k) (k' := k') x
    have h1 := (halts_append_of_exits i1 (by rw [e1])).mp hh
    rw [show (run (precSplit (k := k) (k' := k'))
      ⟨0, unaryConfig (k + k' + 31) x⟩ N1).regs = precCtlB x from by rw [e1]] at h1
    obtain ⟨N2, i2, e2⟩ := run_precSeedBase (k := k) (k' := k') x
    have h2 := (halts_append_of_exits i2 (by rw [e2])).mp h1
    rw [show (run (precSeedBase (k := k) (k' := k'))
      ⟨0, precCtlB x⟩ N2).regs = precCtlC x from by rw [e2]] at h2
    have hdom := (hf.call_halts_iff embedBase_injective hseed hclean).mp
      (halts_prefix_of_halts_append h2)
    obtain ⟨N3, i3, e3⟩ := hf.call_exit embedBase_injective hseed hclean (Part.get_mem hdom)
    rw [callState_precCtlC] at e3
    have h3 := (halts_append_of_exits i3 (by rw [e3])).mp h2
    rw [show (run (renameRegs (embedBase k k') P) ⟨0, precCtlC x⟩ N3).regs =
      precCtlD x ((f x.unpair.1).get hdom) from by rw [e3]] at h3
    obtain ⟨N4, i4, e4⟩ := run_precSaveBase (k := k) (k' := k') x ((f x.unpair.1).get hdom)
    have h4 := (halts_append_of_exits i4 (by rw [e4])).mp h3
    rw [show (run (precSaveBase (k := k) (k' := k'))
      ⟨0, precCtlD x ((f x.unpair.1).get hdom)⟩ N4).regs =
      precLoopState x.unpair.1 0 x.unpair.2 ((f x.unpair.1).get hdom) from by rw [e4]] at h4
    exact (precLoop_halts_iff (k := k) (k' := k') Q hg x.unpair.1 ((f x.unpair.1).get hdom)
      x.unpair.2 (Part.get_mem hdom)).mp (halts_prefix_of_halts_append h4)

/-- **`Code.prec`.** A `congr` corollary of the closure theorem, through `eval_prec_unpair`. -/
theorem CleanPartComputesUnary.codePrec {cf cg : Code} (hf : CleanPartComputesUnary P cf.eval)
    (hg : CleanPartComputesUnary Q cg.eval) :
    CleanPartComputesUnary (precController (k := k) (k' := k') P Q) (Code.prec cf cg).eval :=
  (CleanPartComputesUnary.prec (k := k) (k' := k') P Q hf hg).congr fun x =>
    (eval_prec_unpair cf cg x).symm

end RegisterMachine

end Hilbert10

end SourceCodePrec

/- CodeRfind.lean -/
section SourceCodeRfind

namespace Hilbert10

namespace RegisterMachine

open Nat.Partrec (Code)

/-- Minimisation from an offset, named. -/
def rfindSem (f : ℕ →. ℕ) (a m : ℕ) : Part ℕ :=
  (Nat.rfind fun n => (fun z => z = 0) <$> f (Nat.pair a (n + m))).map (· + m)

/-- The predicate the search minimises, spelled out: `true` means the callee returned zero. -/
private theorem mem_map_decide_true {f : ℕ →. ℕ} {u : ℕ} :
    true ∈ ((fun z => decide (z = 0)) <$> f u) ↔ 0 ∈ f u := by
  rw [Part.map_eq_map, Part.mem_map_iff]
  constructor
  · rintro ⟨z, hz, hz0⟩
    have hz' : z = 0 := by simpa using hz0
    exact hz' ▸ hz
  · intro h
    exact ⟨0, h, by simp⟩

private theorem mem_map_decide_false {f : ℕ →. ℕ} {u : ℕ} :
    false ∈ ((fun z => decide (z = 0)) <$> f u) ↔ ∃ z ∈ f u, z ≠ 0 := by
  rw [Part.map_eq_map, Part.mem_map_iff]
  constructor
  · rintro ⟨z, hz, hz0⟩
    exact ⟨z, hz, by simpa using hz0⟩
  · rintro ⟨z, hz, hz0⟩
    exact ⟨z, hz, by simpa using hz0⟩

/-- **The search characterisation**, counting unsuccessful turns. -/
theorem mem_rfindSem {f : ℕ →. ℕ} {a m y : ℕ} :
    y ∈ rfindSem f a m ↔
      ∃ q, y = q + m ∧ 0 ∈ f (Nat.pair a (q + m)) ∧
        ∀ j < q, ∃ z ∈ f (Nat.pair a (j + m)), z ≠ 0 := by
  rw [rfindSem, Part.mem_map_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [Nat.mem_rfind] at hq
    exact ⟨q, rfl, mem_map_decide_true.mp hq.1,
      fun j hj => mem_map_decide_false.mp (hq.2 hj)⟩
  · rintro ⟨q, rfl, hq, hmin⟩
    exact ⟨q, Nat.mem_rfind.mpr ⟨mem_map_decide_true.mpr hq,
      fun {j} hj => mem_map_decide_false.mpr (hmin j hj)⟩, rfl⟩

/-- **The bridge.** `Code.rfind'`'s evaluation on a paired input is the named search. -/
theorem eval_rfind_eq (cf : Code) (a m : ℕ) :
    (Code.rfind' cf).eval (Nat.pair a m) = rfindSem cf.eval a m := by
  rw [Code.eval, Nat.unpaired, Nat.unpair_pair]
  rfl

/-- The same for an arbitrary input, which is what the machine receives. -/
theorem eval_rfind_unpair (cf : Code) (x : ℕ) :
    (Code.rfind' cf).eval x = rfindSem cf.eval x.unpair.1 x.unpair.2 := by
  conv_lhs => rw [← Nat.pair_unpair x]
  exact eval_rfind_eq cf _ _

variable (k)

/-- The parameter. -/ def sA : Fin (k + 20) := ⟨1, by omega⟩
/-- The current candidate. -/ def sC : Fin (k + 20) := ⟨2, by omega⟩
/-- The temporary. -/ def sT : Fin (k + 20) := ⟨3, by omega⟩

/-- The pairing block. -/
def sPair (i : Fin 9) : Fin (k + 20) := ⟨4 + i.val, by omega⟩

/-- The unpairing block. -/
def sUnpair (i : Fin 6) : Fin (k + 20) := ⟨13 + i.val, by omega⟩

/-- The predicate callee's block. -/
def sCall (i : Fin (k + 1)) : Fin (k + 20) := ⟨19 + i.val, by omega⟩

variable {k}

@[simp] theorem sA_val : (sA k).val = 1 := rfl
@[simp] theorem sC_val : (sC k).val = 2 := rfl
@[simp] theorem sT_val : (sT k).val = 3 := rfl
@[simp] theorem sPair_val (i : Fin 9) : (sPair k i).val = 4 + i.val := rfl
@[simp] theorem sUnpair_val (i : Fin 6) : (sUnpair k i).val = 13 + i.val := rfl
@[simp] theorem sCall_val (i : Fin (k + 1)) : (sCall k i).val = 19 + i.val := rfl

theorem sPair_injective : Function.Injective (sPair k) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem sUnpair_injective : Function.Injective (sUnpair k) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem sCall_injective : Function.Injective (sCall k) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-- **The layout is exhaustive**: `4 + 9 + 6 + (k+1) = k + 20`. -/
theorem sLayout_cases (r : Fin (k + 20)) :
    r = 0 ∨ r = sA k ∨ r = sC k ∨ r = sT k ∨ (∃ i, r = sPair k i) ∨
      (∃ i, r = sUnpair k i) ∨ ∃ i, r = sCall k i := by
  have hr := r.isLt
  rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ (4 ≤ r.val ∧ r.val ≤ 12) ∨
      (13 ≤ r.val ∧ r.val ≤ 18) ∨ 19 ≤ r.val by omega) with h | h | h | h | h | h | h
  · exact Or.inl (Fin.ext (by simpa using h))
  · exact Or.inr (Or.inl (Fin.ext (by simpa using h)))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 4, by omega⟩, Fin.ext (by simp; omega)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 13, by omega⟩, Fin.ext (by simp; omega)⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨r.val - 19, by omega⟩, Fin.ext (by simp; omega)⟩)))))

theorem sFixed_ne :
    (0 : Fin (k + 20)) ≠ sA k ∧ (0 : Fin (k + 20)) ≠ sC k ∧ (0 : Fin (k + 20)) ≠ sT k ∧
    sA k ≠ sC k ∧ sA k ≠ sT k ∧ sC k ≠ sT k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; simp at this)

theorem sFixed_ne' :
    sA k ≠ (0 : Fin (k + 20)) ∧ sC k ≠ (0 : Fin (k + 20)) ∧ sT k ≠ (0 : Fin (k + 20)) ∧
    sC k ≠ sA k ∧ sT k ≠ sA k ∧ sT k ≠ sC k :=
  ⟨sFixed_ne.1.symm, sFixed_ne.2.1.symm, sFixed_ne.2.2.1.symm, sFixed_ne.2.2.2.1.symm,
    sFixed_ne.2.2.2.2.1.symm, sFixed_ne.2.2.2.2.2.symm⟩

theorem sPair_ne_fixed (i : Fin 9) :
    sPair k i ≠ 0 ∧ sPair k i ≠ sA k ∧ sPair k i ≠ sC k ∧ sPair k i ≠ sT k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)

theorem sUnpair_ne_fixed (i : Fin 6) :
    sUnpair k i ≠ 0 ∧ sUnpair k i ≠ sA k ∧ sUnpair k i ≠ sC k ∧ sUnpair k i ≠ sT k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)

theorem sCall_ne_fixed (i : Fin (k + 1)) :
    sCall k i ≠ 0 ∧ sCall k i ≠ sA k ∧ sCall k i ≠ sC k ∧ sCall k i ≠ sT k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)

theorem sPair_ne_fixed' (i : Fin 9) :
    (0 : Fin (k + 20)) ≠ sPair k i ∧ sA k ≠ sPair k i ∧ sC k ≠ sPair k i ∧ sT k ≠ sPair k i :=
  ⟨(sPair_ne_fixed i).1.symm, (sPair_ne_fixed i).2.1.symm, (sPair_ne_fixed i).2.2.1.symm,
    (sPair_ne_fixed i).2.2.2.symm⟩

theorem sUnpair_ne_fixed' (i : Fin 6) :
    (0 : Fin (k + 20)) ≠ sUnpair k i ∧ sA k ≠ sUnpair k i ∧ sC k ≠ sUnpair k i ∧
      sT k ≠ sUnpair k i :=
  ⟨(sUnpair_ne_fixed i).1.symm, (sUnpair_ne_fixed i).2.1.symm, (sUnpair_ne_fixed i).2.2.1.symm,
    (sUnpair_ne_fixed i).2.2.2.symm⟩

theorem sCall_ne_fixed' (i : Fin (k + 1)) :
    (0 : Fin (k + 20)) ≠ sCall k i ∧ sA k ≠ sCall k i ∧ sC k ≠ sCall k i ∧ sT k ≠ sCall k i :=
  ⟨(sCall_ne_fixed i).1.symm, (sCall_ne_fixed i).2.1.symm, (sCall_ne_fixed i).2.2.1.symm,
    (sCall_ne_fixed i).2.2.2.symm⟩

theorem sPair_ne_sUnpair (i : Fin 9) (j : Fin 6) : sPair k i ≠ sUnpair k j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem sPair_ne_sCall (i : Fin 9) (j : Fin (k + 1)) : sPair k i ≠ sCall k j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem sUnpair_ne_sCall (i : Fin 6) (j : Fin (k + 1)) : sUnpair k i ≠ sCall k j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem sUnpair_ne_sPair (j : Fin 6) (i : Fin 9) : sUnpair k j ≠ sPair k i :=
  (sPair_ne_sUnpair i j).symm

theorem sCall_ne_sPair (j : Fin (k + 1)) (i : Fin 9) : sCall k j ≠ sPair k i :=
  (sPair_ne_sCall i j).symm

theorem sCall_ne_sUnpair (j : Fin (k + 1)) (i : Fin 6) : sCall k j ≠ sUnpair k i :=
  (sUnpair_ne_sCall i j).symm

attribute [local simp] sFixed_ne sFixed_ne' sPair_ne_fixed sPair_ne_fixed'
  sUnpair_ne_fixed sUnpair_ne_fixed' sCall_ne_fixed sCall_ne_fixed'
  sPair_ne_sUnpair sPair_ne_sCall sUnpair_ne_sCall
  sUnpair_ne_sPair sCall_ne_sPair sCall_ne_sUnpair

variable (Cf : Program (k + 1))

/-- Compute `Nat.pair a c` in the pairing block. -/
def rfindPairUp : Program (k + 20) :=
  seq (copy (sA k) (sPair k 0) (sT k))
    (seq (copy (sC k) (sPair k 1) (sT k)) (renameRegs (sPair k) pairMachine))

/-- Hand it to the callee and give the pairing block back clean. -/
def rfindSeedCall : Program (k + 20) :=
  seq (copy (sPair k 2) (sCall k 0) (sT k))
    (seq (clear (sPair k 0)) (seq (clear (sPair k 1)) (clear (sPair k 2))))

/-- One evaluation of the predicate at the current candidate. -/
def rfindBody : Program (k + 20) :=
  seq (rfindPairUp (k := k)) (seq (rfindSeedCall (k := k)) (renameRegs (sCall k) Cf))

/-- The search: evaluate, and on a nonzero answer discard it, step the candidate and repeat.

The `dec` at `rfindBody.length` is the branch — a zero answer leaves the loop, anything else
falls into the drain and then the increment, which also jumps back. -/
def rfindLoop : Program (k + 20) :=
  rfindBody (k := k) Cf ++
    [Instr.dec (sCall k 0) ((rfindBody (k := k) Cf).length + 1)
        ((rfindBody (k := k) Cf).length + 3),
      Instr.dec (sCall k 0) ((rfindBody (k := k) Cf).length + 1)
        ((rfindBody (k := k) Cf).length + 2),
      Instr.inc (sC k) 0]

theorem length_rfindLoop :
    (rfindLoop (k := k) Cf).length = (rfindBody (k := k) Cf).length + 3 := by
  simp [rfindLoop]

/-- Split the input. -/
def rfindSplit : Program (k + 20) :=
  seq (copy 0 (sUnpair k 0) (sT k)) (renameRegs (sUnpair k) unpairLoop)

/-- Move the parameter and the initial candidate into place. -/
def rfindSeed : Program (k + 20) :=
  seq (move (sUnpair k 1) (sA k)) (seq (move (sUnpair k 2) (sC k)) (clear 0))

/-- Return the candidate the search stopped at. -/
def rfindFinish : Program (k + 20) := seq (clear (sA k)) (move (sC k) 0)

/-- The whole controller. -/
def rfindController : Program (k + 20) :=
  seq (rfindSplit (k := k))
    (seq (rfindSeed (k := k)) (seq (rfindLoop (k := k) Cf) (rfindFinish (k := k))))

variable {Cf}

/-- The register file at a loop head. -/
def searchState (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sA k then a else if r = sC k then c else 0

/-- After the pairing: the candidate's argument built. -/
def searchPaired (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sA k then a else if r = sC k then c
    else if r = sPair k 0 then a else if r = sPair k 1 then c
    else if r = sPair k 2 then Nat.pair a c else 0

/-- After the callee is seeded and the pairing block cleaned. -/
def searchSeeded (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sA k then a else if r = sC k then c
    else if r = sCall k 0 then Nat.pair a c else 0

/-- After the call. -/
def searchAnswered (a c z : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sA k then a else if r = sC k then c
    else if r = sCall k 0 then z else 0

/-- After the parameter reaches the pairing block. -/
def searchPairA (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sPair k 0 then a
    else if r = sA k then a else if r = sC k then c else 0

/-- After the candidate reaches it. -/
def searchPairB (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sPair k 1 then c else if r = sPair k 0 then a
    else if r = sA k then a else if r = sC k then c else 0

theorem searchPairB_comp_sPair (a c : ℕ) :
    searchPairB (k := k) a c ∘ sPair k = fun i => if i = 0 then a else if i = 1 then c else 0 := by
  funext i
  fin_cases i <;> simp [searchPairB, sPair_injective.eq_iff]

theorem run_rfindPairUp_copyA (a c : ℕ) :
    ∃ N, (∀ m < N, (run (copy (sA k) (sPair k 0) (sT k)) ⟨0, searchState a c⟩ m).pc <
        (copy (sA k) (sPair k 0) (sT k)).length) ∧
      run (copy (sA k) (sPair k 0) (sT k)) ⟨0, searchState a c⟩ N =
        ⟨(copy (sA k) (sPair k 0) (sT k)).length, searchPairA a c⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := sA k) (s := sPair k 0) (t := sT k) (by simp) (by simp) (by simp)
      (searchState (k := k) a c)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [searchState, searchPairA, sPair_injective.eq_iff]

theorem run_rfindPairUp_copyC (a c : ℕ) :
    ∃ N, (∀ m < N, (run (copy (sC k) (sPair k 1) (sT k)) ⟨0, searchPairA a c⟩ m).pc <
        (copy (sC k) (sPair k 1) (sT k)).length) ∧
      run (copy (sC k) (sPair k 1) (sT k)) ⟨0, searchPairA a c⟩ N =
        ⟨(copy (sC k) (sPair k 1) (sT k)).length, searchPairB a c⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := sC k) (s := sPair k 1) (t := sT k) (by simp) (by simp) (by simp)
      (searchPairA (k := k) a c)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [searchPairA, searchPairB, sPair_injective.eq_iff]

theorem run_rfindPairUp_pair (a c : ℕ) :
    ∃ N, (∀ m < N, (run (renameRegs (sPair k) pairMachine) ⟨0, searchPairB a c⟩ m).pc <
        (renameRegs (sPair k) pairMachine).length) ∧
      run (renameRegs (sPair k) pairMachine) ⟨0, searchPairB a c⟩ N =
        ⟨(renameRegs (sPair k) pairMachine).length, searchPaired a c⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    (realises_pairMachine.renameRegs_blockState sPair_injective) (searchPairB (k := k) a c)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_apply sPair_injective, searchPairB_comp_sPair]
    simp only [searchPaired]
    fin_cases i <;> simp [sPair_injective.eq_iff]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [searchPairB, searchPaired]

theorem run_rfindPairUp (a c : ℕ) :
    ∃ N, (∀ m < N, (run (rfindPairUp (k := k)) ⟨0, searchState a c⟩ m).pc <
        (rfindPairUp (k := k)).length) ∧
      run (rfindPairUp (k := k)) ⟨0, searchState a c⟩ N =
        ⟨(rfindPairUp (k := k)).length, searchPaired a c⟩ := by
  rw [rfindPairUp]
  obtain ⟨N1, i1, e1⟩ := run_rfindPairUp_copyA (k := k) a c
  obtain ⟨N2, i2, e2⟩ := run_rfindPairUp_copyC (k := k) a c
  obtain ⟨N3, i3, e3⟩ := run_rfindPairUp_pair (k := k) a c
  obtain ⟨j23, f23⟩ := join_exit i2 e2 i3 e3
  exact ⟨N1 + (N2 + N3), join_exit i1 e1 j23 f23⟩

theorem run_rfindSeedCall (a c : ℕ) :
    ∃ N, (∀ m < N, (run (rfindSeedCall (k := k)) ⟨0, searchPaired a c⟩ m).pc <
        (rfindSeedCall (k := k)).length) ∧
      run (rfindSeedCall (k := k)) ⟨0, searchPaired a c⟩ N =
        ⟨(rfindSeedCall (k := k)).length, searchSeeded a c⟩ := by
  rw [rfindSeedCall]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_copy (r := sPair k 2) (s := sCall k 0) (t := sT k)
        (by simp) (by simp) (by simp)).seq
      ((realises_clear (sPair k 0)).seq
        ((realises_clear (sPair k 1)).seq (realises_clear (sPair k 2)))))
      (searchPaired (k := k) a c)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · fin_cases i <;> simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · by_cases hi : i = 0
    · subst hi; simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
    · simp [searchPaired, searchSeeded, sCall_injective.eq_iff, hi]

theorem callState_searchSeeded (a c z : ℕ) :
    callState (sCall k) (searchSeeded (k := k) a c) z = searchAnswered a c z := by
  classical
  funext r
  by_cases hrng : ∃ i, r = sCall k i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply sCall_injective]
    by_cases hi : i = 0
    · subst hi; simp [searchAnswered]
    · rw [unaryConfig_of_ne hi]
      simp [searchAnswered, sCall_injective.eq_iff, hi]
  · push_neg at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp [searchSeeded, searchAnswered, hrng 0]

/-- **One evaluation of the predicate.** -/
theorem run_rfindBody {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a c z : ℕ)
    (hz : z ∈ f (Nat.pair a c)) :
    ∃ N, (∀ m < N, (run (rfindBody (k := k) Cf) ⟨0, searchState a c⟩ m).pc <
        (rfindBody (k := k) Cf).length) ∧
      run (rfindBody (k := k) Cf) ⟨0, searchState a c⟩ N =
        ⟨(rfindBody (k := k) Cf).length, searchAnswered a c z⟩ := by
  rw [rfindBody]
  obtain ⟨N1, i1, e1⟩ := run_rfindPairUp (k := k) a c
  obtain ⟨N2, i2, e2⟩ := run_rfindSeedCall (k := k) a c
  obtain ⟨N3, i3, e3⟩ :=
    hf.call_exit sCall_injective (regs := searchSeeded (k := k) a c)
      (x := Nat.pair a c) (by simp [searchSeeded])
      (fun i hi => by simp [searchSeeded, sCall_injective.eq_iff, hi]) hz
  rw [callState_searchSeeded] at e3
  obtain ⟨j23, f23⟩ := join_exit i2 e2 i3 e3
  exact ⟨N1 + (N2 + N3), join_exit i1 e1 j23 f23⟩

private theorem getElem?_sBranch :
    (rfindLoop (k := k) Cf)[(rfindBody (k := k) Cf).length]? =
      some (Instr.dec (sCall k 0) ((rfindBody (k := k) Cf).length + 1)
        ((rfindBody (k := k) Cf).length + 3)) := by
  rw [rfindLoop, List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem getElem?_sDrain :
    (rfindLoop (k := k) Cf)[(rfindBody (k := k) Cf).length + 1]? =
      some (Instr.dec (sCall k 0) ((rfindBody (k := k) Cf).length + 1)
        ((rfindBody (k := k) Cf).length + 2)) := by
  rw [rfindLoop, List.getElem?_append_right (by omega)]
  simp

private theorem getElem?_sInc :
    (rfindLoop (k := k) Cf)[(rfindBody (k := k) Cf).length + 2]? =
      some (Instr.inc (sC k) 0) := by
  rw [rfindLoop, List.getElem?_append_right (by omega)]
  simp

private theorem run_body_in_loop {S : Fin (k + 20) → ℕ} {N : ℕ}
    (hin : ∀ m < N, (run (rfindBody (k := k) Cf) ⟨0, S⟩ m).pc <
      (rfindBody (k := k) Cf).length) (m : ℕ) (hm : m ≤ N) :
    run (rfindLoop (k := k) Cf) ⟨0, S⟩ m = run (rfindBody (k := k) Cf) ⟨0, S⟩ m := by
  rw [rfindLoop, run_append_of_lt (fun j hj => hin j (by omega))]

/-- **Zero turn.** The predicate answered zero, so the branch leaves the loop at the current
candidate. -/
theorem run_rfindTurn_zero {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a c : ℕ)
    (hz : 0 ∈ f (Nat.pair a c)) :
    ∃ N, (∀ m < N, (run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ m).pc <
        (rfindLoop (k := k) Cf).length) ∧
      run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ N =
        ⟨(rfindLoop (k := k) Cf).length, searchState a c⟩ := by
  obtain ⟨N, hin, hex⟩ := run_rfindBody (k := k) hf a c 0 hz
  have hb : run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ N =
      ⟨(rfindBody (k := k) Cf).length, searchAnswered a c 0⟩ := by
    rw [run_body_in_loop hin N (Nat.le_refl _), hex]
  refine ⟨N + 1, fun j hj => ?_, ?_⟩
  · rcases (show j ≤ N by omega).lt_or_eq with hlt | rfl
    · rw [run_body_in_loop hin j (by omega), length_rfindLoop]
      have := hin j hlt
      omega
    · rw [hb, length_rfindLoop]
      exact show (rfindBody (k := k) Cf).length < (rfindBody (k := k) Cf).length + 3 by omega
  · rw [show N + 1 = N + 1 from rfl, run_add, hb, run_one,
      step_dec_zero (getElem?_sBranch (Cf := Cf)) (by simp [searchAnswered]), length_rfindLoop]
    refine congrArg _ (funext fun r => ?_)
    rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [searchAnswered, searchState]

/-- **Nonzero turn.** The predicate answered something else, so the loop discards it, steps the
candidate and returns to the head. The step count is positive, which is what the halting-time
induction needs. -/
theorem run_rfindTurn_ne {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a c z : ℕ)
    (hzm : z ∈ f (Nat.pair a c)) (hz : z ≠ 0) :
    ∃ N, 0 < N ∧ (∀ m < N, (run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ m).pc <
        (rfindLoop (k := k) Cf).length) ∧
      run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ N = ⟨0, searchState a (c + 1)⟩ := by
  obtain ⟨N, hin, hex⟩ := run_rfindBody (k := k) hf a c z hzm
  have hval : searchAnswered (k := k) a c z (sCall k 0) = z := by simp [searchAnswered]
  have hb : run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ N =
      ⟨(rfindBody (k := k) Cf).length, searchAnswered a c z⟩ := by
    rw [run_body_in_loop hin N (Nat.le_refl _), hex]
  have hstep : step (rfindLoop (k := k) Cf)
      ⟨(rfindBody (k := k) Cf).length, searchAnswered a c z⟩ =
      ⟨(rfindBody (k := k) Cf).length + 1,
        Function.update (searchAnswered (k := k) a c z) (sCall k 0) (z - 1)⟩ := by
    rw [step_dec_pos (getElem?_sBranch (Cf := Cf)) (by rw [hval]; exact hz), hval]
  have hdrain : run (rfindLoop (k := k) Cf)
      ⟨(rfindBody (k := k) Cf).length + 1,
        Function.update (searchAnswered (k := k) a c z) (sCall k 0) (z - 1)⟩ z =
      ⟨(rfindBody (k := k) Cf).length + 2,
        Function.update (searchAnswered (k := k) a c z) (sCall k 0) 0⟩ := by
    have h := run_drain (getElem?_sDrain (Cf := Cf))
      (Function.update (searchAnswered (k := k) a c z) (sCall k 0) (z - 1))
    rw [Function.update_self, Function.update_idem,
      show z - 1 + 1 = z from by omega] at h
    exact h
  refine ⟨N + (1 + (z + 1)), by omega, fun j hj => ?_, ?_⟩
  · rcases (show j ≤ N ∨ (N + 1 ≤ j ∧ j ≤ N + z) ∨ j = N + 1 + z by omega)
      with hle | ⟨h1, h2⟩ | rfl
    · rcases hle.lt_or_eq with hlt | rfl
      · rw [run_body_in_loop hin j (by omega), length_rfindLoop]
        have := hin j hlt
        omega
      · rw [hb, length_rfindLoop]
        exact show (rfindBody (k := k) Cf).length < (rfindBody (k := k) Cf).length + 3 by omega
    · rw [show j = N + 1 + (j - N - 1) by omega, run_add, run_add, run_one, hb, hstep,
        run_drain_partial (getElem?_sDrain (Cf := Cf)) _ (j - N - 1)
          (by rw [Function.update_self]; omega), length_rfindLoop]
      exact show (rfindBody (k := k) Cf).length + 1 <
        (rfindBody (k := k) Cf).length + 3 by omega
    · rw [show N + 1 + z = N + 1 + z from rfl, run_add, run_add, run_one, hb, hstep, hdrain,
        length_rfindLoop]
      exact show (rfindBody (k := k) Cf).length + 2 <
        (rfindBody (k := k) Cf).length + 3 by omega
  · rw [show N + (1 + (z + 1)) = N + 1 + z + 1 by omega, run_add, run_add, run_add,
      run_one, run_one, hb, hstep, hdrain, step_inc (getElem?_sInc (Cf := Cf))]
    refine congrArg _ (funext fun r => ?_)
    rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · by_cases hi : i = 0
      · subst hi; simp [searchAnswered, searchState]
      · simp [searchAnswered, searchState, sCall_injective.eq_iff, hi]

/-- A halting loop forces the predicate to converge at the current candidate. -/
theorem rfindLoop_call_dom {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a c : ℕ)
    (hh : Halts (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩) : (f (Nat.pair a c)).Dom := by
  have hbody : Halts (rfindBody (k := k) Cf) ⟨0, searchState a c⟩ := by
    rw [rfindLoop] at hh
    exact halts_prefix_of_halts_append hh
  rw [rfindBody] at hbody
  obtain ⟨N1, i1, e1⟩ := run_rfindPairUp (k := k) a c
  have h1 := (halts_append_of_exits i1 (by rw [e1])).mp hbody
  rw [show (run (rfindPairUp (k := k)) ⟨0, searchState a c⟩ N1).regs =
    searchPaired a c from by rw [e1]] at h1
  obtain ⟨N2, i2, e2⟩ := run_rfindSeedCall (k := k) a c
  have h2 := (halts_append_of_exits i2 (by rw [e2])).mp h1
  rw [show (run (rfindSeedCall (k := k)) ⟨0, searchPaired a c⟩ N2).regs =
    searchSeeded a c from by rw [e2]] at h2
  exact (hf.call_halts_iff sCall_injective (regs := searchSeeded (k := k) a c)
    (x := Nat.pair a c) (by simp [searchSeeded])
    (fun i hi => by simp [searchSeeded, sCall_injective.eq_iff, hi])).mp h2

/-- **Soundness, with an explicit halting time.** A loop that halts at time `N` from candidate
`q + m` exhibits a stopping point `d ≥ q`, together with the failures in between. -/
theorem rfindLoop_sound_at {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a m : ℕ) :
    ∀ N q, Halted (rfindLoop (k := k) Cf)
        (run (rfindLoop (k := k) Cf) ⟨0, searchState a (q + m)⟩ N) →
      ∃ d, 0 ∈ f (Nat.pair a (d + m)) ∧ q ≤ d ∧
        ∀ j, q ≤ j → j < d → ∃ z ∈ f (Nat.pair a (j + m)), z ≠ 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro q hN
    have hdom := rfindLoop_call_dom (k := k) hf a (q + m) ⟨N, hN⟩
    by_cases hz : (f (Nat.pair a (q + m))).get hdom = 0
    · exact ⟨q, hz ▸ Part.get_mem hdom, Nat.le_refl q,
        fun j h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
    · obtain ⟨steps, hpos, hin, hex⟩ :=
        run_rfindTurn_ne (k := k) hf a (q + m) _ (Part.get_mem hdom) hz
      have hle : steps ≤ N := by
        by_contra hlt
        exact absurd hN (Nat.not_le.mpr (hin N (Nat.not_le.mp hlt)))
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [run_add, hex] at hN
      have hnext : Halted (rfindLoop (k := k) Cf)
          (run (rfindLoop (k := k) Cf) ⟨0, searchState a (q + 1 + m)⟩ t) := by
        rw [show q + 1 + m = q + m + 1 from by omega]
        exact hN
      obtain ⟨d, hd0, hdq, hdj⟩ := ih t (by omega) (q + 1) hnext
      refine ⟨d, hd0, by omega, fun j h1 h2 => ?_⟩
      rcases (show j = q ∨ q + 1 ≤ j by omega) with rfl | h3
      · exact ⟨_, Part.get_mem hdom, hz⟩
      · exact hdj j h3 h2

/-- **Segment completeness.** Given `q` failures, the loop walks from candidate `m` to `q + m`. -/
theorem run_rfindFailures {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a m : ℕ) :
    ∀ q, (∀ j < q, ∃ z ∈ f (Nat.pair a (j + m)), z ≠ 0) →
      ∃ steps, (∀ s < steps, (run (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ s).pc <
          (rfindLoop (k := k) Cf).length) ∧
        run (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ steps =
          ⟨0, searchState a (q + m)⟩ := by
  intro q
  induction q with
  | zero =>
    intro _
    refine ⟨0, fun s hs => absurd hs (Nat.not_lt_zero s), ?_⟩
    rw [run_zero, show (0 : ℕ) + m = m from Nat.zero_add m]
  | succ q ih =>
    intro hfail
    obtain ⟨s1, i1, e1⟩ := ih (fun j hj => hfail j (by omega))
    obtain ⟨z, hz, hz0⟩ := hfail q (by omega)
    obtain ⟨s2, _, i2, e2⟩ := run_rfindTurn_ne (k := k) hf a (q + m) z hz hz0
    rw [show q + m + 1 = q + 1 + m from by omega] at e2
    exact ⟨s1 + s2, run_segment_trans i1 e1 i2 e2⟩

/-- **The loop's exact exit.** -/
theorem run_rfindLoop {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a m y : ℕ)
    (hy : y ∈ rfindSem f a m) :
    ∃ N, (∀ s < N, (run (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ s).pc <
        (rfindLoop (k := k) Cf).length) ∧
      run (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ N =
        ⟨(rfindLoop (k := k) Cf).length, searchState a y⟩ := by
  obtain ⟨q, rfl, hq, hmin⟩ := mem_rfindSem.mp hy
  obtain ⟨s1, i1, e1⟩ := run_rfindFailures (k := k) hf a m q hmin
  obtain ⟨s2, i2, e2⟩ := run_rfindTurn_zero (k := k) hf a (q + m) hq
  exact ⟨s1 + s2, run_segment_trans i1 e1 i2 e2⟩

/-- **The semantic endpoint of the loop.** -/
theorem rfindLoop_halts_iff {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a m : ℕ) :
    Halts (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ ↔ (rfindSem f a m).Dom := by
  constructor
  · rintro ⟨N, hN⟩
    have hN' : Halted (rfindLoop (k := k) Cf)
        (run (rfindLoop (k := k) Cf) ⟨0, searchState a (0 + m)⟩ N) := by
      rw [show (0 : ℕ) + m = m from Nat.zero_add m]
      exact hN
    obtain ⟨d, hd0, _, hdj⟩ := rfindLoop_sound_at (k := k) hf a m N 0 hN'
    exact Part.dom_iff_mem.mpr ⟨d + m,
      mem_rfindSem.mpr ⟨d, rfl, hd0, fun j hj => hdj j (Nat.zero_le j) hj⟩⟩
  · intro hd
    obtain ⟨N, _, hex⟩ :=
      run_rfindLoop (k := k) hf a m ((rfindSem f a m).get hd) (Part.get_mem hd)
    exact ⟨N, by rw [hex]; exact Nat.le_refl _⟩

/-- After the input has been copied to the unpairing block. -/
def rfindCtlA (x : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sUnpair k 0 then x else if r = 0 then x else 0

/-- After unpairing. -/
def rfindCtlB (x : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sUnpair k 1 then x.unpair.1 else if r = sUnpair k 2 then x.unpair.2
    else if r = 0 then x else 0

theorem run_rfindSplit (x : ℕ) :
    ∃ N, (∀ m < N, (run (rfindSplit (k := k)) ⟨0, unaryConfig (k + 19) x⟩ m).pc <
        (rfindSplit (k := k)).length) ∧
      run (rfindSplit (k := k)) ⟨0, unaryConfig (k + 19) x⟩ N =
        ⟨(rfindSplit (k := k)).length, rfindCtlB x⟩ := by
  rw [rfindSplit]
  obtain ⟨N1, i1, e1⟩ :=
    realises_copy (r := (0 : Fin (k + 20))) (s := sUnpair k 0) (t := sT k)
      (by simp) (by simp) (by simp) (unaryConfig (k + 19) x)
  have e1' : run (copy 0 (sUnpair k 0) (sT k)) ⟨0, unaryConfig (k + 19) x⟩ N1 =
      ⟨(copy 0 (sUnpair k 0) (sT k)).length, rfindCtlA x⟩ := by
    rw [e1]
    refine congrArg _ (funext fun r => ?_)
    rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [unaryConfig, rfindCtlA, sUnpair_injective.eq_iff]
  obtain ⟨N2, hu2, hu3⟩ := run_unpairLoop x
  obtain ⟨i2, e2⟩ :=
    run_renameRegs_of_exit sUnpair_injective hu2 hu3 (regs := rfindCtlA (k := k) x)
      (fun i => by
        rcases (show i = 0 ∨ i ≠ 0 by tauto) with rfl | hi
        · simp [rfindCtlA, unaryConfig]
        · simp [rfindCtlA, unaryConfig, sUnpair_injective.eq_iff, hi])
  have e2' : run (renameRegs (sUnpair k) unpairLoop) ⟨0, rfindCtlA x⟩ N2 =
      ⟨(renameRegs (sUnpair k) unpairLoop).length, rfindCtlB x⟩ := by
    rw [e2]
    refine congrArg _ (funext fun r => ?_)
    rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (sUnpair_ne_fixed i).1 hi)]
      simp [rfindCtlA, rfindCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (sUnpair_ne_fixed i).2.1 hi)]
      simp [rfindCtlA, rfindCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (sUnpair_ne_fixed i).2.2.1 hi)]
      simp [rfindCtlA, rfindCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (sUnpair_ne_fixed i).2.2.2 hi)]
      simp [rfindCtlA, rfindCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨j, hj⟩; exact (sUnpair_ne_sPair j i) hj)]
      simp [rfindCtlA, rfindCtlB]
    · rw [sUnpair_injective.extend_apply]
      simp only [rfindCtlB]
      fin_cases i <;> simp [sUnpair_injective.eq_iff]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨j, hj⟩; exact (sUnpair_ne_sCall j i) hj)]
      simp [rfindCtlA, rfindCtlB]
  exact ⟨N1 + N2, join_exit i1 e1' i2 e2'⟩

theorem run_rfindSeed (x : ℕ) :
    ∃ N, (∀ m < N, (run (rfindSeed (k := k)) ⟨0, rfindCtlB x⟩ m).pc <
        (rfindSeed (k := k)).length) ∧
      run (rfindSeed (k := k)) ⟨0, rfindCtlB x⟩ N =
        ⟨(rfindSeed (k := k)).length, searchState x.unpair.1 x.unpair.2⟩ := by
  rw [rfindSeed]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move (r := sUnpair k 1) (s := sA k) (by simp)).seq
      ((realises_move (r := sUnpair k 2) (s := sC k) (by simp)).seq
        (realises_clear (0 : Fin (k + 20))))) (rfindCtlB (k := k) x)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · fin_cases i <;> simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]

theorem run_rfindFinish (a y : ℕ) :
    ∃ N, (∀ m < N, (run (rfindFinish (k := k)) ⟨0, searchState a y⟩ m).pc <
        (rfindFinish (k := k)).length) ∧
      run (rfindFinish (k := k)) ⟨0, searchState a y⟩ N =
        ⟨(rfindFinish (k := k)).length, unaryConfig (k + 19) y⟩ := by
  rw [rfindFinish]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_clear (sA k)).seq
      (realises_move (r := sC k) (s := (0 : Fin (k + 20))) (by simp)))
      (searchState (k := k) a y)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [searchState, unaryConfig]

/-- **`Code.rfind'`'s closure theorem.** -/
theorem CleanPartComputesUnary.rfind' {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) :
    CleanPartComputesUnary (rfindController (k := k) Cf)
      fun x => rfindSem f x.unpair.1 x.unpair.2 := by
  intro x
  refine ⟨fun y hy => ?_, fun hh => ?_⟩
  · obtain ⟨N1, i1, e1⟩ := run_rfindSplit (k := k) x
    obtain ⟨N2, i2, e2⟩ := run_rfindSeed (k := k) x
    obtain ⟨N3, i3, e3⟩ := run_rfindLoop (k := k) hf x.unpair.1 x.unpair.2 y hy
    obtain ⟨N4, i4, e4⟩ := run_rfindFinish (k := k) x.unpair.1 y
    obtain ⟨j34, f34⟩ := join_exit i3 e3 i4 e4
    obtain ⟨j234, f234⟩ := join_exit i2 e2 j34 f34
    exact ⟨N1 + (N2 + (N3 + N4)), join_exit i1 e1 j234 f234⟩
  · obtain ⟨N1, i1, e1⟩ := run_rfindSplit (k := k) x
    have h1 := (halts_append_of_exits i1 (by rw [e1])).mp hh
    rw [show (run (rfindSplit (k := k)) ⟨0, unaryConfig (k + 19) x⟩ N1).regs =
      rfindCtlB x from by rw [e1]] at h1
    obtain ⟨N2, i2, e2⟩ := run_rfindSeed (k := k) x
    have h2 := (halts_append_of_exits i2 (by rw [e2])).mp h1
    rw [show (run (rfindSeed (k := k)) ⟨0, rfindCtlB x⟩ N2).regs =
      searchState x.unpair.1 x.unpair.2 from by rw [e2]] at h2
    exact (rfindLoop_halts_iff (k := k) hf x.unpair.1 x.unpair.2).mp
      (halts_prefix_of_halts_append h2)

/-- **`Code.rfind'`.** `congr` through the source-semantics bridge, and nothing else. -/
theorem CleanPartComputesUnary.codeRfind {cf : Code} (hf : CleanPartComputesUnary Cf cf.eval) :
    CleanPartComputesUnary (rfindController (k := k) Cf) (Code.rfind' cf).eval :=
  (CleanPartComputesUnary.rfind' (k := k) hf).congr fun x => (eval_rfind_unpair cf x).symm

end RegisterMachine

end Hilbert10

end SourceCodeRfind

/- CodeMachine.lean -/
section SourceCodeMachine

namespace Hilbert10

namespace RegisterMachine

open Nat.Partrec (Code)

/-- **Every code is computed by a clean machine.** -/
theorem exists_cleanMachine (c : Code) :
    ∃ (k : ℕ) (P : Program (k + 1)), CleanPartComputesUnary P c.eval := by
  induction c with
  | zero =>
    exact ⟨0, zeroMachine 0, computesUnary_zeroMachine.toPart.toClean.congr fun x => rfl⟩
  | succ =>
    exact ⟨0, succMachine 0, computesUnary_succMachine.toPart.toClean.congr fun x => rfl⟩
  | left => exact ⟨5, leftMachine, cleanPartComputesUnary_leftMachine.congr fun x => rfl⟩
  | right => exact ⟨5, rightMachine, cleanPartComputesUnary_rightMachine.congr fun x => rfl⟩
  | pair cf cg ihf ihg =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    obtain ⟨kg, Pg, hg⟩ := ihg
    exact ⟨kf + kg + 12, _, hf.codePair hg⟩
  | comp cf cg ihf ihg =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    obtain ⟨kg, Pg, hg⟩ := ihg
    have hf' := hf.widen (k' := max kf kg)
      (σ := Fin.castLE (by omega)) (Fin.castLE_injective _) (by simp)
    have hg' := hg.widen (k' := max kf kg)
      (σ := Fin.castLE (by omega)) (Fin.castLE_injective _) (by simp)
    exact ⟨max kf kg, _, (hg'.comp hf').congr fun x => rfl⟩
  | prec cf cg ihf ihg =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    obtain ⟨kg, Pg, hg⟩ := ihg
    exact ⟨kf + kg + 31, _, CleanPartComputesUnary.codePrec (k := kf) (k' := kg) Pf Pg hf hg⟩
  | rfind' cf ihf =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    exact ⟨kf + 19, _, CleanPartComputesUnary.codeRfind hf⟩

/-- **The graph endpoint.** A fixed machine whose trace relation is exactly the code's graph —
which is what #21 arithmetises. -/
theorem exists_machine_graph (c : Code) :
    ∃ (k : ℕ) (P : Program (k + 1)), ∀ x y, Accepts P x y ↔ y ∈ c.eval x := by
  obtain ⟨k, P, h⟩ := exists_cleanMachine c
  exact ⟨k, P, fun x y => h.accepts_iff x y⟩

end RegisterMachine

end Hilbert10

end SourceCodeMachine
