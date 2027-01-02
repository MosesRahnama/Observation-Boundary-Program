/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import ObservationBoundary.Meta.MatrixTermination.DPRM.Packing

import Mathlib.Tactic.Push

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Diophantine machine acceptance

Adaptation of Cameron Freer, Hilbert10, tag v2.4.0, Hilbert10/Internal/.
The sources are grouped by subject. Imports, local scopes and proof steps target Lean 4.22.0-rc4.
The adjacent LICENSE contains the original Apache 2.0 license.
Sources: SelectorRegs.lean SelectorRegsGlobal.lean SelectorRegsDioph.lean
-/

/- SelectorRegs.lean -/
section SourceSelectorRegs

namespace Hilbert10

namespace RegisterMachine

variable {k : ℕ}

namespace Instr

/-- The target of the ordinary branch. -/
def jumpPos : Instr k → ℕ
  | .inc _ j => j
  | .dec _ jpos _ => jpos

/-- The target of the zero branch; an increment has none. -/
def jumpZero : Instr k → ℕ
  | .inc _ _ => 0
  | .dec _ _ jzero => jzero

/-- Whether a zero branch exists at all. -/
def branches : Instr k → ℕ
  | .inc _ _ => 0
  | .dec _ _ _ => 1

/-- The register the instruction acts on, and whose value its branch tests. -/
def testReg : Instr k → Fin k
  | .inc r _ => r
  | .dec r _ _ => r

/-- What the ordinary branch adds to register `r`. -/
def gainAt [DecidableEq (Fin k)] (r : Fin k) : Instr k → ℕ
  | .inc r' _ => if r' = r then 1 else 0
  | .dec _ _ _ => 0

/-- What the ordinary branch removes from register `r`; also which decrements test `r`. -/
def lossAt [DecidableEq (Fin k)] (r : Fin k) : Instr k → ℕ
  | .inc _ _ => 0
  | .dec r' _ _ => if r' = r then 1 else 0

theorem gainAt_le_one (r : Fin k) (I : Instr k) : gainAt r I ≤ 1 := by
  unfold gainAt; split <;> [split; skip] <;> omega

theorem lossAt_le_one (r : Fin k) (I : Instr k) : lossAt r I ≤ 1 := by
  unfold lossAt; split <;> [skip; split] <;> omega

end Instr

/-- Two configurations agreeing on the program counter and every register are equal. -/
theorem config_ext {c₁ c₂ : Config k} (hpc : c₁.pc = c₂.pc) (hr : ∀ r, c₁.regs r = c₂.regs r) :
    c₁ = c₂ := by
  obtain ⟨p₁, r₁⟩ := c₁
  obtain ⟨p₂, r₂⟩ := c₂
  simp only [Config.mk.injEq]
  exact ⟨hpc, funext hr⟩

/-- **The sub-sums stay one-hot.** A coefficient family bounded by `1`, summed against either
selector of a one-hot pair, is itself at most `1`. Every register equation below is an instance,
which is why no register equation can carry. -/
theorem subSum_le_one {L : ℕ} {A Z g : Fin L → ℕ} (hg : ∀ p, g p ≤ 1)
    (hone : (∑ p : Fin L, (A p + Z p)) = 1) :
    (∑ p : Fin L, g p * A p) ≤ 1 ∧ (∑ p : Fin L, g p * Z p) ≤ 1 := by
  constructor
  · calc (∑ p : Fin L, g p * A p) ≤ ∑ p : Fin L, (A p + Z p) :=
          Finset.sum_le_sum fun p _ => by
            calc g p * A p ≤ 1 * A p := Nat.mul_le_mul_right _ (hg p)
              _ = A p := one_mul _
              _ ≤ A p + Z p := Nat.le_add_right _ _
      _ = 1 := hone
  · calc (∑ p : Fin L, g p * Z p) ≤ ∑ p : Fin L, (A p + Z p) :=
          Finset.sum_le_sum fun p _ => by
            calc g p * Z p ≤ 1 * Z p := Nat.mul_le_mul_right _ (hg p)
              _ = Z p := one_mul _
              _ ≤ A p + Z p := Nat.le_add_left _ _
      _ = 1 := hone

/-- **The selector conditions at one step, for an arbitrary program on `k + 1` registers.**

Read in order: the selectors are one-hot; the program counter names the selected instruction and
jumps to its target; every register has its own subtraction-free update equation; only a
decrement may take a zero branch, and a zero branch on `r` forces `r` to vanish; every register
has a positive residual; and each selected target fits. -/
def BlockStepK (P : Program (k + 1)) (w pcHere pcNext : ℕ)
    (regsHere regsNext res : Fin (k + 1) → ℕ) (A Z : Fin P.length → ℕ) : Prop :=
  (∑ p : Fin P.length, (A p + Z p)) = 1 ∧
  pcHere = ∑ p : Fin P.length, (p : ℕ) * (A p + Z p) ∧
  pcNext = ∑ p : Fin P.length, ((P.get p).jumpPos * A p + (P.get p).jumpZero * Z p) ∧
  (∀ r, regsNext r + ∑ p : Fin P.length, (P.get p).lossAt r * A p
    = regsHere r + ∑ p : Fin P.length, (P.get p).gainAt r * A p) ∧
  (∀ p, Z p ≤ (P.get p).branches) ∧
  (∀ r, (∑ p : Fin P.length, (P.get p).lossAt r * Z p) = 1 → regsHere r = 0) ∧
  (∀ r, regsHere r = res r + ∑ p : Fin P.length, (P.get p).lossAt r * A p) ∧
  (∀ r, res r < 2 ^ w) ∧
  (∀ p, A p = 1 → (P.get p).jumpPos < 2 ^ w) ∧
  (∀ p, Z p = 1 → (P.get p).jumpZero < 2 ^ w) ∧
  pcNext < 2 ^ w ∧ (∀ r, regsNext r < 2 ^ w)

/-- The ordinary selector of a configuration: the instruction at the program counter is selected
unless it is a decrement whose tested register has run out. -/
private def ordFlagK (P : Program (k + 1)) (c : Config (k + 1)) (p : Fin P.length) : ℕ :=
  if (P.get p).branches = 1 ∧ c.regs ((P.get p).testReg) = 0 then 0 else 1

theorem ordFlagK_le_one (P : Program (k + 1)) (c : Config (k + 1)) (p : Fin P.length) :
    ordFlagK P c p ≤ 1 := by
  unfold ordFlagK; split <;> omega

/-- **The blockwise equivalence, for an arbitrary program on `k + 1` registers.** -/
theorem blockStepK_iff (P : Program (k + 1)) (w n : ℕ) (cs : ℕ → Config (k + 1))
    (hfit : ∀ i, FitsConfig w (cs i)) :
    (∀ i < n, EncodedStep P w (configCode w (cs i)) (configCode w (cs (i + 1)))) ↔
      ∃ A Z : ℕ → Fin P.length → ℕ, ∃ res : ℕ → Fin (k + 1) → ℕ, ∀ i < n,
        BlockStepK P w (cs i).pc (cs (i + 1)).pc (cs i).regs (cs (i + 1)).regs (res i)
          (A i) (Z i) := by
  constructor
  · intro h
    refine ⟨fun i p => if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0,
      fun i p => if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0,
      fun i r => (cs i).regs r - ∑ p : Fin P.length, (P.get p).lossAt r *
        (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0), ?_⟩
    intro i hi
    dsimp only
    have hstep := h i hi
    have hpc : (cs i).pc < P.length := by
      have := configField_zero_lt_of_encodedStep hstep
      rwa [field_configCode_zero (hfit i)] at this
    obtain ⟨hfits, hz⟩ := (encodedStep_iff (hfit i) hpc).mp hstep
    have hnext : cs (i + 1) = step P (cs i) :=
      configCode_injective (hfit (i + 1)) hfits hz
    set q : Fin P.length := ⟨(cs i).pc, hpc⟩ with hq
    have hget : step P (cs i) = (P.get q).exec (cs i).regs :=
      step_of_getElem? (by simp [hq])
    -- every sum collapses to the selected instruction
    have hsumA : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0))
          = f q * ordFlagK P (cs i) q := by
      intro f
      have e : (fun p : Fin P.length =>
          f p * (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0))
          = fun p : Fin P.length =>
            if (p : ℕ) = (cs i).pc then f p * ordFlagK P (cs i) p else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · rw [if_pos hp, if_pos hp]
        · rw [if_neg hp, if_neg hp, Nat.mul_zero]
      rw [show (∑ p : Fin P.length,
          f p * (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0))
          = ∑ p : Fin P.length,
            (if (p : ℕ) = (cs i).pc then f p * ordFlagK P (cs i) p else 0) from by rw [e],
        sum_indicator hpc]
    have hsumZ : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = f q * (1 - ordFlagK P (cs i) q) := by
      intro f
      have e : (fun p : Fin P.length =>
          f p * (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = fun p : Fin P.length =>
            if (p : ℕ) = (cs i).pc then f p * (1 - ordFlagK P (cs i) p) else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · rw [if_pos hp, if_pos hp]
        · rw [if_neg hp, if_neg hp, Nat.mul_zero]
      rw [show (∑ p : Fin P.length,
          f p * (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = ∑ p : Fin P.length,
            (if (p : ℕ) = (cs i).pc then f p * (1 - ordFlagK P (cs i) p) else 0) from by rw [e],
        sum_indicator hpc]
    have hsum1 : (∑ p : Fin P.length,
        ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
          + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))) = 1 := by
      have e : (fun p : Fin P.length =>
          (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = fun p : Fin P.length => if (p : ℕ) = (cs i).pc then 1 else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hle := ordFlagK_le_one P (cs i) p
          rw [if_pos hp, if_pos hp, if_pos hp]
          omega
        · rw [if_neg hp, if_neg hp, if_neg hp]
      rw [show (∑ p : Fin P.length,
          ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0)))
          = ∑ p : Fin P.length, (if (p : ℕ) = (cs i).pc then 1 else 0) from by rw [e]]
      simpa using sum_indicator hpc (fun _ => 1)
    have hsumPc : (∑ p : Fin P.length, (p : ℕ) *
        ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
          + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))) = (cs i).pc := by
      have e : (fun p : Fin P.length => (p : ℕ) *
          ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0)))
          = fun p : Fin P.length => if (p : ℕ) = (cs i).pc then (p : ℕ) else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hle := ordFlagK_le_one P (cs i) p
          rw [if_pos hp, if_pos hp, if_pos hp,
            show ordFlagK P (cs i) p + (1 - ordFlagK P (cs i) p) = 1 from by omega, Nat.mul_one]
        · rw [if_neg hp, if_neg hp, if_neg hp]
          simp
      rw [show (∑ p : Fin P.length, (p : ℕ) *
          ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0)))
          = ∑ p : Fin P.length, (if (p : ℕ) = (cs i).pc then (p : ℕ) else 0) from by rw [e],
        sum_indicator hpc (fun p => (p : ℕ))]
    have hbr : ∀ r, (cs i).regs r < 2 ^ w := (hfit i).2
    have hb0 : (cs (i + 1)).pc < 2 ^ w := (hfit (i + 1)).1
    have hb1 : ∀ r, (cs (i + 1)).regs r < 2 ^ w := (hfit (i + 1)).2
    rcases hinstr : (P.get q) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩
    · -- an increment
      have hord : ordFlagK P (cs i) q = 1 := by
        unfold ordFlagK
        rw [hinstr]
        simp [Instr.branches]
      have hexec : cs (i + 1) = ⟨j, Function.update (cs i).regs r ((cs i).regs r + 1)⟩ := by
        rw [hnext, hget, hinstr]
        rfl
      have hpcn : (cs (i + 1)).pc = j := by rw [hexec]
      have hrn : ∀ s, (cs (i + 1)).regs s
          = (cs i).regs s + (if r = s then 1 else 0) := by
        intro s
        rw [hexec]
        by_cases hs : s = r
        · subst hs; simp
        · simp [Function.update_of_ne hs, Ne.symm hs]
      refine ⟨hsum1, hsumPc.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩ <;>
        (try dsimp only)
      · rw [Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
          hsumZ (fun p => (P.get p).jumpZero), hord, hinstr]
        simp [Instr.jumpPos, hpcn]
      · intro s
        rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hord,
          hinstr, hrn s]
        simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one]
        split <;> omega
      · intro p
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hpq : p = q := Fin.ext hp
          rw [if_pos hp, hpq, hord]
          simp
        · simp [hp]
      · intro s hzs
        exfalso
        rw [hsumZ (fun p => (P.get p).lossAt s), hord] at hzs
        simp at hzs
      · intro s
        rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
        simp [Instr.lossAt]
      · intro s
        rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
        simp only [Instr.lossAt, Nat.mul_one, Nat.sub_zero]
        exact hbr s
      · intro p hA
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hpq : p = q := Fin.ext hp
          rw [hpq, hinstr]
          simpa [Instr.jumpPos, hpcn] using hb0
        · rw [if_neg hp] at hA; omega
      · intro p hZ
        by_cases hp : (p : ℕ) = (cs i).pc
        · rw [if_pos hp, show p = q from Fin.ext hp, hord] at hZ; omega
        · rw [if_neg hp] at hZ; omega
      · exact hb1
    · -- a decrement
      rcases eq_or_ne ((cs i).regs r) 0 with hz0 | hz0
      · -- the zero branch
        have hord : ordFlagK P (cs i) q = 0 := by
          unfold ordFlagK
          rw [hinstr]
          simp [Instr.branches, Instr.testReg, hz0]
        have hexec : cs (i + 1) = ⟨jzero, (cs i).regs⟩ := by
          rw [hnext, hget, hinstr]
          simp only [Instr.exec]
          rw [if_pos hz0]
        have hpcn : (cs (i + 1)).pc = jzero := by rw [hexec]
        have hrn : ∀ s, (cs (i + 1)).regs s = (cs i).regs s := by intro s; rw [hexec]
        refine ⟨hsum1, hsumPc.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩ <;>
          (try dsimp only)
        · rw [Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
            hsumZ (fun p => (P.get p).jumpZero), hord, hinstr]
          simp [Instr.jumpZero, hpcn]
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hord,
            hrn s]
          simp
        · intro p
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [if_pos hp, hpq, hord, hinstr]
            simp [Instr.branches]
          · simp [hp]
        · intro s hzs
          rw [hsumZ (fun p => (P.get p).lossAt s), hord, hinstr] at hzs
          simp only [Instr.lossAt, Nat.sub_zero, Nat.mul_one] at hzs
          by_cases hs : r = s
          · subst hs; exact hz0
          · rw [if_neg hs] at hzs; omega
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord]
          simp
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord]
          simpa using hbr s
        · intro p hA
          by_cases hp : (p : ℕ) = (cs i).pc
          · rw [if_pos hp, show p = q from Fin.ext hp, hord] at hA; omega
          · rw [if_neg hp] at hA; omega
        · intro p hZ
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [hpq, hinstr]
            simpa [Instr.jumpZero, hpcn] using hb0
          · rw [if_neg hp] at hZ; omega
        · exact hb1
      · -- the positive branch
        have hord : ordFlagK P (cs i) q = 1 := by
          unfold ordFlagK
          rw [hinstr]
          simp [Instr.branches, Instr.testReg, hz0]
        have hexec : cs (i + 1)
            = ⟨jpos, Function.update (cs i).regs r ((cs i).regs r - 1)⟩ := by
          rw [hnext, hget, hinstr]
          simp only [Instr.exec]
          rw [if_neg hz0]
        have hpcn : (cs (i + 1)).pc = jpos := by rw [hexec]
        have hpos : 0 < (cs i).regs r := Nat.pos_of_ne_zero hz0
        have hrn : ∀ s, (cs (i + 1)).regs s + (if r = s then 1 else 0) = (cs i).regs s := by
          intro s
          rw [hexec]
          by_cases hs : s = r
          · subst hs; simp; omega
          · simp [Function.update_of_ne hs, Ne.symm hs]
        refine ⟨hsum1, hsumPc.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩ <;>
          (try dsimp only)
        · rw [Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
            hsumZ (fun p => (P.get p).jumpZero), hord, hinstr]
          simp [Instr.jumpPos, hpcn]
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hord,
            hinstr]
          simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one, Nat.add_zero]
          exact hrn s
        · intro p
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [if_pos hp, hpq, hord, hinstr]
            simp [Instr.branches]
          · simp [hp]
        · intro s hzs
          exfalso
          rw [hsumZ (fun p => (P.get p).lossAt s), hord] at hzs
          simp at hzs
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
          simp only [Instr.lossAt, Nat.mul_one]
          have := hrn s
          by_cases hs : r = s
          · subst hs; rw [if_pos rfl] at this ⊢; omega
          · rw [if_neg hs] at this ⊢; omega
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
          simp only [Instr.lossAt, Nat.mul_one]
          have := hbr s
          omega
        · intro p hA
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [hpq, hinstr]
            simpa [Instr.jumpPos, hpcn] using hb0
          · rw [if_neg hp] at hA; omega
        · intro p hZ
          by_cases hp : (p : ℕ) = (cs i).pc
          · rw [if_pos hp, show p = q from Fin.ext hp, hord] at hZ; omega
          · rw [if_neg hp] at hZ; omega
        · exact hb1
  · rintro ⟨A, Z, res, h⟩ i hi
    obtain ⟨hone, hpcH, hpcN, hupd, hzb, hzero, hres, hresb, htA, htZ, hpb, hrb⟩ := h i hi
    obtain ⟨q, hq1, hq0⟩ := exists_unique_of_sum_eq_one hone
    have hcollapse : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * (A i p + Z i p)) = f q * (A i q + Z i q) :=
      fun f => sum_eq_of_vanishing fun p hp => by
        have := hq0 p hp; rw [show A i p + Z i p = 0 from by omega, Nat.mul_zero]
    have hpcq : (cs i).pc = (q : ℕ) := by
      rw [hpcH, show (∑ p : Fin P.length, (p : ℕ) * (A i p + Z i p))
        = (q : ℕ) * (A i q + Z i q) from hcollapse _, hq1, mul_one]
    have hpcLt : (cs i).pc < P.length := by rw [hpcq]; exact q.isLt
    have hAZ : (A i q = 1 ∧ Z i q = 0) ∨ (A i q = 0 ∧ Z i q = 1) := by omega
    have hsumA : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * A i p) = f q * A i q :=
      fun f => sum_eq_of_vanishing fun p hp => by
        have := hq0 p hp; rw [show A i p = 0 from by omega, Nat.mul_zero]
    have hsumZ : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * Z i p) = f q * Z i q :=
      fun f => sum_eq_of_vanishing fun p hp => by
        have := hq0 p hp; rw [show Z i p = 0 from by omega, Nat.mul_zero]
    have hget : step P (cs i) = (P.get ⟨(cs i).pc, hpcLt⟩).exec (cs i).regs :=
      step_of_getElem? (by simp)
    have hqe : (⟨(cs i).pc, hpcLt⟩ : Fin P.length) = q := Fin.ext hpcq
    rw [hqe] at hget
    have hnext : cs (i + 1) = step P (cs i) := by
      rw [hget]
      rcases hinstr : (P.get q) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩
      · -- an increment: the zero selector is forced off
        have hZq : Z i q = 0 := by
          have := hzb q
          rw [hinstr] at this
          simpa [Instr.branches] using this
        have hAq : A i q = 1 := by omega
        have hpcn : (cs (i + 1)).pc = j := by
          rw [hpcN, Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
            hsumZ (fun p => (P.get p).jumpZero), hAq, hZq, hinstr]
          simp [Instr.jumpPos]
        have hrn : ∀ s, (cs (i + 1)).regs s
            = (cs i).regs s + (if r = s then 1 else 0) := by
          intro s
          have hu := hupd s
          rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hAq,
            hinstr] at hu
          simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one, Nat.add_zero] at hu
          exact hu
        simp only [Instr.exec]
        refine config_ext (by simpa using hpcn) fun s => ?_
        change (cs (i + 1)).regs s = Function.update (cs i).regs r ((cs i).regs r + 1) s
        rcases eq_or_ne s r with rfl | hs
        · rw [Function.update_self]
          have h1 := hrn s
          rw [if_pos rfl] at h1
          omega
        · rw [Function.update_of_ne hs]
          have h1 := hrn s
          rw [if_neg (Ne.symm hs)] at h1
          omega
      · rcases hAZ with ⟨hAq, hZq⟩ | ⟨hAq, hZq⟩
        · -- the positive branch
          have hloss : (∑ p : Fin P.length, (P.get p).lossAt r * A i p) = 1 := by
            rw [hsumA (fun p => (P.get p).lossAt r), hAq, hinstr]
            simp [Instr.lossAt]
          have hpos : 0 < (cs i).regs r := by have := hres r; omega
          have hpcn : (cs (i + 1)).pc = jpos := by
            rw [hpcN, Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
              hsumZ (fun p => (P.get p).jumpZero), hAq, hZq, hinstr]
            simp [Instr.jumpPos]
          have hrn : ∀ s, (cs (i + 1)).regs s + (if r = s then 1 else 0) = (cs i).regs s := by
            intro s
            have hu := hupd s
            rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hAq,
              hinstr] at hu
            simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one, Nat.add_zero] at hu
            exact hu
          simp only [Instr.exec]
          rw [if_neg (by omega : ¬ (cs i).regs r = 0)]
          refine config_ext (by simpa using hpcn) fun s => ?_
          change (cs (i + 1)).regs s = Function.update (cs i).regs r ((cs i).regs r - 1) s
          rcases eq_or_ne s r with rfl | hs
          · rw [Function.update_self]
            have h1 := hrn s
            rw [if_pos rfl] at h1
            omega
          · rw [Function.update_of_ne hs]
            have h1 := hrn s
            rw [if_neg (Ne.symm hs)] at h1
            omega
        · -- the zero branch
          have hzsum : (∑ p : Fin P.length, (P.get p).lossAt r * Z i p) = 1 := by
            rw [hsumZ (fun p => (P.get p).lossAt r), hZq, hinstr]
            simp [Instr.lossAt]
          have hr0 : (cs i).regs r = 0 := hzero r hzsum
          have hpcn : (cs (i + 1)).pc = jzero := by
            rw [hpcN, Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
              hsumZ (fun p => (P.get p).jumpZero), hAq, hZq, hinstr]
            simp [Instr.jumpZero]
          have hrn : ∀ s, (cs (i + 1)).regs s = (cs i).regs s := by
            intro s
            have hu := hupd s
            rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s),
              hAq] at hu
            simp only [Nat.mul_zero, Nat.add_zero] at hu
            exact hu
          simp only [Instr.exec]
          rw [if_pos hr0]
          exact config_ext (by simpa using hpcn) fun s => by simpa using hrn s
    have hfits : FitsConfig w (step P (cs i)) := by rw [← hnext]; exact hfit (i + 1)
    have := encodedStep_configCode (hfit i) hfits hpcLt
    rwa [← hnext] at this

end RegisterMachine

end Hilbert10

end SourceSelectorRegs

/- SelectorRegsGlobal.lean -/
section SourceSelectorRegsGlobal

namespace Hilbert10

namespace RegisterMachine

variable {k : ℕ} {P : Program (k + 1)} {w n R : ℕ}

/-- The `w`-bit data mask over `t` blocks of width `W`. -/
def laneMaskAt (W w t : ℕ) : ℕ := (2 ^ w - 1) * geom (2 ^ W) t

/-- The one-bit-per-block mask over `t` blocks of width `W`. -/
def bitMaskAt (W t : ℕ) : ℕ := geom (2 ^ W) t

theorem lane_normAt {W w t X : ℕ} (hv : w ≤ W) (h : Nat.IsBinarySubmask X (laneMaskAt W w t)) :
    X = fieldsCode W (fun i : Fin t => configField W X i) ∧
      ∀ i : Fin t, configField W X i < 2 ^ w :=
  packed_eq_fieldsCode hv h

theorem selector_normAt {W t S : ℕ} (hW : 1 ≤ W)
    (h : Nat.IsBinarySubmask S (bitMaskAt W t)) :
    S = fieldsCode W (fun i : Fin t => configField W S i) ∧
      ∀ i : Fin t, configField W S i < 2 := by
  have hb : Nat.IsBinarySubmask S ((2 ^ 1 - 1) * geom (2 ^ W) t) := by
    simpa [bitMaskAt] using h
  have := packed_eq_fieldsCode (v := 1) (W := W) hW hb
  simpa using this

theorem laneOfAt {W w t : ℕ} (hv : w ≤ W) (f : Fin t → ℕ) (hf : ∀ i, f i < 2 ^ w) :
    Nat.IsBinarySubmask (fieldsCode W f) (laneMaskAt W w t) := by
  have hlt : (2 : ℕ) ^ w ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hv
  rw [laneMaskAt]
  refine (isBinarySubmask_constMask_iff hv).mpr
    ⟨fieldsCode_lt (fun i => lt_of_lt_of_le (hf i) hlt), fun i hi => ?_⟩
  rw [field_fieldsCode (fun j => lt_of_lt_of_le (hf j) hlt) ⟨i, hi⟩]
  exact hf ⟨i, hi⟩

theorem bitOfAt {W t : ℕ} (hW : 1 ≤ W) (f : Fin t → ℕ) (hf : ∀ i, f i < 2) :
    Nat.IsBinarySubmask (fieldsCode W f) (bitMaskAt W t) := by
  have hlt : (2 : ℕ) ≤ 2 ^ W := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  rw [bitMaskAt, show geom (2 ^ W) t = (2 ^ 1 - 1) * geom (2 ^ W) t from by norm_num]
  refine (isBinarySubmask_constMask_iff (v := 1) hW).mpr
    ⟨fieldsCode_lt (fun i => lt_of_lt_of_le (hf i) hlt), fun i hi => ?_⟩
  rw [field_fieldsCode (fun j => lt_of_lt_of_le (hf j) hlt) ⟨i, hi⟩]
  simpa using hf ⟨i, hi⟩

/-- The instruction index a branch belongs to. -/
def branchIdx (P : Program (k + 1)) : Fin P.length ⊕ Fin P.length → ℕ
  | .inl p => (p : ℕ)
  | .inr p => (p : ℕ)

/-- The target a branch jumps to. -/
def branchTgt (P : Program (k + 1)) : Fin P.length ⊕ Fin P.length → ℕ
  | .inl p => (P.get p).jumpPos
  | .inr p => (P.get p).jumpZero

theorem branchIdx_lt (hlen : P.length < 2 ^ w) (c : Fin P.length ⊕ Fin P.length) :
    branchIdx P c < 2 ^ w := by
  cases c with
  | inl p => exact lt_of_lt_of_le p.isLt (by omega)
  | inr p => exact lt_of_lt_of_le p.isLt (by omega)

theorem two_pow_lt_block (w k : ℕ) : 2 ^ w < 2 ^ (w * (k + 2) + 1) :=
  Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

theorem two_mul_length_lt_block (hlen : P.length < 2 ^ w) :
    2 * P.length < 2 ^ (w * (k + 2) + 1) := by
  have h1 : (2 : ℕ) ^ (w + 1) ≤ 2 ^ (w * (k + 2) + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h2 : (2 : ℕ) ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
  omega

/-- The zero branch's carry bound at the wider block. -/
theorem zero_carry_block {x s z : ℕ} (hx : x < 2 ^ w) (hs : s ≤ 1) (hz : z < 2 ^ w) :
    x + s * (2 ^ w - 1) + z < 2 ^ (w * (k + 2) + 1) := by
  have hpos : 0 < (2 : ℕ) ^ w := Nat.two_pow_pos w
  have hpos2 : 0 < (2 : ℕ) ^ (w * (k + 2) + 1) := Nat.two_pow_pos _
  have hdouble : (2 : ℕ) ^ (w * (k + 2) + 1) = 2 * 2 ^ (w * (k + 2)) := by rw [pow_succ]; ring
  have hsq : (2 : ℕ) ^ w * 2 ^ w ≤ 2 ^ (w * (k + 2)) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hsb : s * (2 ^ w - 1) ≤ 2 ^ w - 1 := by
    calc s * (2 ^ w - 1) ≤ 1 * (2 ^ w - 1) := Nat.mul_le_mul_right _ hs
      _ = 2 ^ w - 1 := one_mul _
  rcases Nat.lt_or_ge (2 ^ w) 2 with hsmall | hbig
  · have h1 : (2 : ℕ) ^ w = 1 := by omega
    have hzero : x + s * (2 ^ w - 1) + z = 0 := by rw [h1]; omega
    omega
  · have h4 : 2 * 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ hbig
    omega

/-- **The global selector conditions for an arbitrary program on `k + 1` registers.**

`X j` is lane `j` of the packed run: `X 0` the program counter, `X r.succ` register `r`.
`S (.inl p)` and `S (.inr p)` are instruction `p`'s two branch lanes, and `Res r`, `Zres r` are
register `r`'s two residual lanes. -/
def GlobalConditionsK (P : Program (k + 1)) (w n R : ℕ) (X : Fin (k + 2) → ℕ)
    (S : Fin P.length ⊕ Fin P.length → ℕ) (Res Zres : Fin (k + 1) → ℕ) : Prop :=
  P.length < 2 ^ w ∧
  (∀ j, Nat.IsBinarySubmask (X j) (laneMaskAt (w * (k + 2) + 1) w (n + 1))) ∧
  R = ∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * X j ∧
  (∀ c, Nat.IsBinarySubmask (S c) (bitMaskAt (w * (k + 2) + 1) n)) ∧
  (∑ c, S c) = bitMaskAt (w * (k + 2) + 1) n ∧
  X 0 % (2 ^ (w * (k + 2) + 1)) ^ n = ∑ c, branchIdx P c * S c ∧
  X 0 / 2 ^ (w * (k + 2) + 1) = ∑ c, branchTgt P c * S c ∧
  (∀ r, X r.succ / 2 ^ (w * (k + 2) + 1)
      + ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p)
    = X r.succ % (2 ^ (w * (k + 2) + 1)) ^ n
      + ∑ p : Fin P.length, (P.get p).gainAt r * S (.inl p)) ∧
  (∀ p, (P.get p).branches = 0 → S (.inr p) = 0) ∧
  (∀ r, X r.succ % (2 ^ (w * (k + 2) + 1)) ^ n
      + (∑ p : Fin P.length, (P.get p).lossAt r * S (.inr p)) * (2 ^ w - 1) + Zres r
    = laneMaskAt (w * (k + 2) + 1) w n) ∧
  (∀ r, Nat.IsBinarySubmask (Zres r) (laneMaskAt (w * (k + 2) + 1) w n)) ∧
  (∀ r, X r.succ % (2 ^ (w * (k + 2) + 1)) ^ n
    = Res r + ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p)) ∧
  (∀ r, Nat.IsBinarySubmask (Res r) (laneMaskAt (w * (k + 2) + 1) w n)) ∧
  (∀ c, S c = 0 ∨ branchTgt P c < 2 ^ w)

/-- **Soundness of the global system.** -/
theorem globalConditionsK_sound {X : Fin (k + 2) → ℕ}
    {S : Fin P.length ⊕ Fin P.length → ℕ} {Res Zres : Fin (k + 1) → ℕ}
    (h : GlobalConditionsK P w n R X S Res Zres) :
    P.length < 2 ^ w ∧
      Nat.IsBinarySubmask R (guardMask (w * (k + 2)) (n + 1)) ∧
      ∀ i < n, EncodedStep P w (configField (w * (k + 2) + 1) R i)
        (configField (w * (k + 2) + 1) R (i + 1)) := by
  obtain ⟨hlen, hmX, hR, hmS, hsum, hpcEq, hjump, hupd, hzb, hzeq, hzm, hres, hresm, htgt⟩ := h
  have hwW : w ≤ w * (k + 2) + 1 := by nlinarith
  have h1W : 1 ≤ w * (k + 2) + 1 := by omega
  have hwlt : (2 : ℕ) ^ w < 2 ^ (w * (k + 2) + 1) := two_pow_lt_block w k
  have hpowmul : ((2 : ℕ) ^ w) ^ (k + 2) = 2 ^ (w * (k + 2)) := by rw [← pow_mul]
  have hstep : (2 : ℕ) ^ (w * (k + 2)) < 2 ^ (w * (k + 2) + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  -- normalise every packed witness once
  have eX : ∀ j, X j = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin (n + 1) => configField (w * (k + 2) + 1) (X j) i) :=
    fun j => (lane_normAt hwW (hmX j)).1
  have bX : ∀ j, ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) (X j) i < 2 ^ w :=
    fun j => (lane_normAt hwW (hmX j)).2
  have eS : ∀ c, S c = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i) :=
    fun c => (selector_normAt h1W (hmS c)).1
  have bS : ∀ c, ∀ i : Fin n, configField (w * (k + 2) + 1) (S c) i < 2 :=
    fun c => (selector_normAt h1W (hmS c)).2
  have eRes : ∀ r, Res r = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => configField (w * (k + 2) + 1) (Res r) i) :=
    fun r => (lane_normAt hwW (hresm r)).1
  have bRes : ∀ r, ∀ i : Fin n, configField (w * (k + 2) + 1) (Res r) i < 2 ^ w :=
    fun r => (lane_normAt hwW (hresm r)).2
  have bZres : ∀ r, ∀ i : Fin n, configField (w * (k + 2) + 1) (Zres r) i < 2 ^ w :=
    fun r => (lane_normAt hwW (hzm r)).2
  have eZres : ∀ r, Zres r = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => configField (w * (k + 2) + 1) (Zres r) i) :=
    fun r => (lane_normAt hwW (hzm r)).1
  -- the lanes reassemble `R` blockwise
  have hbd : ∀ i : Fin (n + 1),
      fieldsCode w (fun j : Fin (k + 2) => configField (w * (k + 2) + 1) (X j) i)
        < 2 ^ (w * (k + 2) + 1) := by
    intro i
    have h1 := fieldsCode_lt (w := w) (fun j : Fin (k + 2) => bX j i)
    omega
  have hRe : R = fieldsCode (w * (k + 2) + 1) (fun i : Fin (n + 1) =>
      fieldsCode w (fun j : Fin (k + 2) => configField (w * (k + 2) + 1) (X j) i)) := by
    rw [hR, show (∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * X j)
        = ∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * fieldsCode (w * (k + 2) + 1)
          (fun i : Fin (n + 1) => configField (w * (k + 2) + 1) (X j) i) from
      Finset.sum_congr rfl fun j _ => congrArg _ (eX j),
      fieldsCode_sum_smul]
    exact congrArg _ (funext fun i => (fieldsCode_eq_sum w _).symm)
  have hblk : ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) R i
      = fieldsCode w (fun j : Fin (k + 2) => configField (w * (k + 2) + 1) (X j) i) := by
    intro i
    rw [hRe, field_fieldsCode hbd i]
  have hRblk : ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) R i < 2 ^ (w * (k + 2)) := by
    intro i
    rw [hblk i]
    have h1 := fieldsCode_lt (w := w) (fun j : Fin (k + 2) => bX j i)
    omega
  have hRlt : R < (2 ^ (w * (k + 2) + 1)) ^ (n + 1) := by
    rw [hRe]
    exact fieldsCode_lt hbd
  refine ⟨hlen, isBinarySubmask_guardMask_iff.mpr ⟨hRlt, fun i hi => hRblk ⟨i, hi⟩⟩, ?_⟩
  -- decode: each lane is read off directly
  set cs : ℕ → Config (k + 1) :=
    fun i => decodeConfig w (configField (w * (k + 2) + 1) R i) with hcs
  have hcode : ∀ i : Fin (n + 1), configCode w (cs i) = configField (w * (k + 2) + 1) R i :=
    fun i => configCode_decodeConfig (by simpa using hRblk i)
  have hfitcs : ∀ i, FitsConfig w (cs i) := fun _ => fits_decodeConfig
  have hlane : ∀ (i : Fin (n + 1)) (j : Fin (k + 2)),
      configField w (configField (w * (k + 2) + 1) R i) (j : ℕ)
        = configField (w * (k + 2) + 1) (X j) i := by
    intro i j
    rw [hblk i, field_fieldsCode (fun j => bX j i) j]
  have hpcv : ∀ i : Fin (n + 1), (cs i).pc = configField (w * (k + 2) + 1) (X 0) i := by
    intro i
    change configField w (configField (w * (k + 2) + 1) R i) 0 = _
    exact hlane i 0
  have hregv : ∀ (i : Fin (n + 1)) (r : Fin (k + 1)),
      (cs i).regs r = configField (w * (k + 2) + 1) (X r.succ) i := by
    intro i r
    change configField w (configField (w * (k + 2) + 1) R i) ((r : ℕ) + 1) = _
    exact hlane i r.succ
  -- the selectors are one-hot in every block
  have hone : ∀ i : Fin n,
      (∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i) = 1 := by
    have hbit : bitMaskAt (w * (k + 2) + 1) n
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 1) := by
      rw [fieldsCode_const]; simp [bitMaskAt]
    have hkey : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => ∑ c : Fin P.length ⊕ Fin P.length,
          configField (w * (k + 2) + 1) (S c) i)
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 1) := by
      rw [← fieldsCode_sum (w * (k + 2) + 1) Finset.univ
        (fun c => fun i : Fin n => configField (w * (k + 2) + 1) (S c) i),
        show (∑ c : Fin P.length ⊕ Fin P.length, fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i))
            = ∑ c : Fin P.length ⊕ Fin P.length, S c from
          Finset.sum_congr rfl fun c _ => (eS c).symm, hsum, hbit]
    have hcard : Fintype.card (Fin P.length ⊕ Fin P.length) = 2 * P.length := by
      rw [Fintype.card_sum, Fintype.card_fin]; ring
    have h2L : 2 * P.length < 2 ^ (w * (k + 2) + 1) := two_mul_length_lt_block hlen
    have hbdd : ∀ i : Fin n,
        (∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i)
          < 2 ^ (w * (k + 2) + 1) := by
      intro i
      have hle : (∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i)
          ≤ ∑ _c : Fin P.length ⊕ Fin P.length, 1 :=
        Finset.sum_le_sum fun c _ => by have := bS c i; omega
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard] at hle
      omega
    have hone_lt : (1 : ℕ) < 2 ^ (w * (k + 2) + 1) := by
      calc (1 : ℕ) < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (w * (k + 2) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact fun i => congrFun (fieldsCode_injective hbdd (fun _ => hone_lt) hkey) i
  have honeL : ∀ i : Fin n, (∑ p : Fin P.length,
      (configField (w * (k + 2) + 1) (S (.inl p)) i
        + configField (w * (k + 2) + 1) (S (.inr p)) i)) = 1 := by
    intro i
    calc (∑ p : Fin P.length, (configField (w * (k + 2) + 1) (S (.inl p)) i
          + configField (w * (k + 2) + 1) (S (.inr p)) i))
        = (∑ p : Fin P.length, configField (w * (k + 2) + 1) (S (.inl p)) i)
            + ∑ p : Fin P.length, configField (w * (k + 2) + 1) (S (.inr p)) i :=
          Finset.sum_add_distrib
      _ = ∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i :=
          (Fintype.sum_sum_type (fun c => configField (w * (k + 2) + 1) (S c) i)).symm
      _ = 1 := hone i
  -- truncation and shift, for every lane
  have hmod : ∀ j : Fin (k + 2), X j % (2 ^ (w * (k + 2) + 1)) ^ n
      = fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X j) i) := by
    intro j
    conv_lhs => rw [eX j]
    exact fieldsCode_mod_pow (fun i => lt_trans (bX j i) hwlt)
  have hdiv : ∀ j : Fin (k + 2), X j / 2 ^ (w * (k + 2) + 1)
      = fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X j) ((i : ℕ) + 1)) := by
    intro j
    conv_lhs => rw [eX j]
    exact fieldsCode_div _ _ (lt_trans (bX j 0) hwlt)
  -- the sub-sums, blockwise
  have hsubA : ∀ (g : Fin P.length → ℕ), (∀ p, g p ≤ 1) → ∀ i : Fin n,
      (∑ p : Fin P.length, g p * configField (w * (k + 2) + 1) (S (.inl p)) i) ≤ 1 :=
    fun g hg i => (subSum_le_one hg (honeL i)).1
  have hsubZ : ∀ (g : Fin P.length → ℕ), (∀ p, g p ≤ 1) → ∀ i : Fin n,
      (∑ p : Fin P.length, g p * configField (w * (k + 2) + 1) (S (.inr p)) i) ≤ 1 :=
    fun g hg i => (subSum_le_one hg (honeL i)).2
  have hlossle : ∀ r : Fin (k + 1), ∀ p : Fin P.length, (P.get p).lossAt r ≤ 1 :=
    fun r p => Instr.lossAt_le_one r _
  have hgainle : ∀ r : Fin (k + 1), ∀ p : Fin P.length, (P.get p).gainAt r ≤ 1 :=
    fun r p => Instr.gainAt_le_one r _
  -- the aggregate equations, blockwise
  have hA : ∀ i : Fin n, configField (w * (k + 2) + 1) (X 0) i
      = ∑ p : Fin P.length, (p : ℕ) * (configField (w * (k + 2) + 1) (S (.inl p)) i
        + configField (w * (k + 2) + 1) (S (.inr p)) i) := by
    have heq : (∑ c : Fin P.length ⊕ Fin P.length, branchIdx P c * fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i))
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (X 0) i) := by
      rw [← hmod 0, hpcEq]
      exact Finset.sum_congr rfl fun c _ => congrArg _ (eS c).symm
    have hkey := (fieldsCode_selected_smul_eq_iff (m := branchIdx P) hone
      (fun c _ => Or.inr (lt_trans (branchIdx_lt hlen c) hwlt))
      (fun i => lt_trans (bX 0 i.castSucc) hwlt)).mp heq
    intro i
    calc configField (w * (k + 2) + 1) (X 0) i
        = ∑ c : Fin P.length ⊕ Fin P.length,
            branchIdx P c * configField (w * (k + 2) + 1) (S c) i := (hkey i).symm
      _ = (∑ p : Fin P.length,
            branchIdx P (.inl p) * configField (w * (k + 2) + 1) (S (.inl p)) i)
            + ∑ p : Fin P.length,
              branchIdx P (.inr p) * configField (w * (k + 2) + 1) (S (.inr p)) i :=
          Fintype.sum_sum_type (fun c => branchIdx P c * configField (w * (k + 2) + 1) (S c) i)
      _ = ∑ p : Fin P.length, ((p : ℕ) * configField (w * (k + 2) + 1) (S (.inl p)) i
            + (p : ℕ) * configField (w * (k + 2) + 1) (S (.inr p)) i) :=
          Finset.sum_add_distrib.symm
      _ = ∑ p : Fin P.length, (p : ℕ) * (configField (w * (k + 2) + 1) (S (.inl p)) i
            + configField (w * (k + 2) + 1) (S (.inr p)) i) :=
          Finset.sum_congr rfl fun p _ => (Nat.mul_add _ _ _).symm
  have hB : ∀ i : Fin n, configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1)
      = ∑ p : Fin P.length, ((P.get p).jumpPos * configField (w * (k + 2) + 1) (S (.inl p)) i
        + (P.get p).jumpZero * configField (w * (k + 2) + 1) (S (.inr p)) i) := by
    have heq : (∑ c : Fin P.length ⊕ Fin P.length, branchTgt P c * fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i))
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1)) := by
      rw [← hdiv 0, hjump]
      exact Finset.sum_congr rfl fun c _ => congrArg _ (eS c).symm
    have hkey := (fieldsCode_selected_smul_eq_iff (m := branchTgt P) hone
      (fun c _ => by
        rcases htgt c with hzero | hfit
        · exact Or.inl fun i => by rw [hzero]; simp [configField]
        · exact Or.inr (lt_trans hfit hwlt))
      (fun i => by
        have h1 : configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1) < 2 ^ w :=
          bX 0 ⟨(i : ℕ) + 1, by omega⟩
        exact lt_trans h1 hwlt)).mp heq
    intro i
    calc configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1)
        = ∑ c : Fin P.length ⊕ Fin P.length,
            branchTgt P c * configField (w * (k + 2) + 1) (S c) i := (hkey i).symm
      _ = (∑ p : Fin P.length,
            branchTgt P (.inl p) * configField (w * (k + 2) + 1) (S (.inl p)) i)
            + ∑ p : Fin P.length,
              branchTgt P (.inr p) * configField (w * (k + 2) + 1) (S (.inr p)) i :=
          Fintype.sum_sum_type (fun c => branchTgt P c * configField (w * (k + 2) + 1) (S c) i)
      _ = ∑ p : Fin P.length,
            ((P.get p).jumpPos * configField (w * (k + 2) + 1) (S (.inl p)) i
              + (P.get p).jumpZero * configField (w * (k + 2) + 1) (S (.inr p)) i) :=
          Finset.sum_add_distrib.symm
  have hC : ∀ (r : Fin (k + 1)) (i : Fin n),
      configField (w * (k + 2) + 1) (X r.succ) ((i : ℕ) + 1)
        + ∑ p : Fin P.length,
          (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i
      = configField (w * (k + 2) + 1) (X r.succ) i
        + ∑ p : Fin P.length,
          (P.get p).gainAt r * configField (w * (k + 2) + 1) (S (.inl p)) i := by
    intro r
    have heq : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) ((i : ℕ) + 1)
          + ∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i)
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) i
            + ∑ p : Fin P.length,
              (P.get p).gainAt r * configField (w * (k + 2) + 1) (S (.inl p)) i) := by
      rw [← fieldsCode_add, ← fieldsCode_add, ← fieldsCode_sum_smul, ← fieldsCode_sum_smul,
        ← hdiv r.succ, ← hmod r.succ,
        show (∑ p : Fin P.length, (P.get p).lossAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inl p)) i))
          = ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm,
        show (∑ p : Fin P.length, (P.get p).gainAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inl p)) i))
          = ∑ p : Fin P.length, (P.get p).gainAt r * S (.inl p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm]
      exact hupd r
    refine fun i => congrFun (fieldsCode_injective (fun i => ?_) (fun i => ?_) heq) i
    · have h1 : configField (w * (k + 2) + 1) (X r.succ) ((i : ℕ) + 1) < 2 ^ w :=
        bX r.succ ⟨(i : ℕ) + 1, by omega⟩
      have h2 := hsubA (fun p => (P.get p).lossAt r) (hlossle r) i
      omega
    · have h1 : configField (w * (k + 2) + 1) (X r.succ) (i : ℕ) < 2 ^ w :=
        bX r.succ i.castSucc
      have h2 := hsubA (fun p => (P.get p).gainAt r) (hgainle r) i
      omega
  have hD : ∀ (r : Fin (k + 1)) (i : Fin n),
      configField (w * (k + 2) + 1) (X r.succ) i
      + (∑ p : Fin P.length,
          (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) * (2 ^ w - 1)
      + configField (w * (k + 2) + 1) (Zres r) i = 2 ^ w - 1 := by
    intro r
    have hlaneEq : laneMaskAt (w * (k + 2) + 1) w n
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 2 ^ w - 1) :=
      (fieldsCode_const _ _).symm
    have heq : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) i
          + (∑ p : Fin P.length,
              (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) * (2 ^ w - 1)
          + configField (w * (k + 2) + 1) (Zres r) i)
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 2 ^ w - 1) := by
      rw [← fieldsCode_add, ← fieldsCode_add, ← hlaneEq, ← hzeq r, ← hmod r.succ, ← eZres r,
        show (fun i : Fin n => (∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) * (2 ^ w - 1))
          = (fun i : Fin n => (2 ^ w - 1) * ∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) from
            funext fun i => Nat.mul_comm _ _,
        ← fieldsCode_smul, ← fieldsCode_sum_smul,
        show (∑ p : Fin P.length, (P.get p).lossAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inr p)) i))
          = ∑ p : Fin P.length, (P.get p).lossAt r * S (.inr p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm]
      rw [Nat.mul_comm (2 ^ w - 1)
        (∑ p : Fin P.length, (P.get p).lossAt r * S (.inr p))]
    refine fun i => congrFun (fieldsCode_injective (fun i => ?_)
      (fun _ => lt_trans (by omega : 2 ^ w - 1 < 2 ^ w) hwlt) heq) i
    have h1 : configField (w * (k + 2) + 1) (X r.succ) (i : ℕ) < 2 ^ w := bX r.succ i.castSucc
    exact zero_carry_block h1 (hsubZ (fun p => (P.get p).lossAt r) (hlossle r) i) (bZres r i)
  have hE : ∀ (r : Fin (k + 1)) (i : Fin n),
      configField (w * (k + 2) + 1) (X r.succ) i
        = configField (w * (k + 2) + 1) (Res r) i
          + ∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i := by
    intro r
    have heq : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) i)
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (Res r) i
            + ∑ p : Fin P.length,
              (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i) := by
      rw [← fieldsCode_add, ← fieldsCode_sum_smul, ← hmod r.succ, ← eRes r,
        show (∑ p : Fin P.length, (P.get p).lossAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inl p)) i))
          = ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm]
      exact hres r
    refine fun i => congrFun (fieldsCode_injective
      (fun i => lt_trans (show configField (w * (k + 2) + 1) (X r.succ) (i : ℕ) < 2 ^ w from
        bX r.succ i.castSucc) hwlt) (fun i => ?_) heq) i
    have h1 : configField (w * (k + 2) + 1) (Res r) (i : ℕ) < 2 ^ w := bRes r i
    have h2 := hsubA (fun p => (P.get p).lossAt r) (hlossle r) i
    omega
  -- assemble
  intro i hi
  rw [show configField (w * (k + 2) + 1) R i = configCode w (cs i) from (hcode ⟨i, by omega⟩).symm,
    show configField (w * (k + 2) + 1) R (i + 1) = configCode w (cs (i + 1)) from
      (hcode ⟨i + 1, by omega⟩).symm]
  refine (blockStepK_iff P w n cs hfitcs).mpr
    ⟨fun i p => configField (w * (k + 2) + 1) (S (.inl p)) i,
      fun i p => configField (w * (k + 2) + 1) (S (.inr p)) i,
      fun i r => configField (w * (k + 2) + 1) (Res r) i, ?_⟩ i hi
  intro j hj
  dsimp only
  refine ⟨honeL ⟨j, hj⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (cs j).pc = configField (w * (k + 2) + 1) (X 0) j from hpcv ⟨j, by omega⟩]
    exact hA ⟨j, hj⟩
  · rw [show (cs (j + 1)).pc = configField (w * (k + 2) + 1) (X 0) (j + 1) from
      hpcv ⟨j + 1, by omega⟩]
    exact hB ⟨j, hj⟩
  · intro r
    rw [show (cs (j + 1)).regs r = configField (w * (k + 2) + 1) (X r.succ) (j + 1) from
        hregv ⟨j + 1, by omega⟩ r,
      show (cs j).regs r = configField (w * (k + 2) + 1) (X r.succ) j from hregv ⟨j, by omega⟩ r]
    exact hC r ⟨j, hj⟩
  · intro p
    dsimp only
    rcases Nat.eq_zero_or_pos ((P.get p).branches) with hz | hz
    · rw [hzb p hz]
      simp [configField]
    · have h1 : configField (w * (k + 2) + 1) (S (.inr p)) j < 2 := bS (.inr p) ⟨j, hj⟩
      omega
  · intro r hzsum
    have hd := hD r ⟨j, hj⟩
    dsimp only at hd
    rw [hzsum, one_mul] at hd
    rw [show (cs j).regs r = configField (w * (k + 2) + 1) (X r.succ) j from hregv ⟨j, by omega⟩ r]
    have h1 : configField (w * (k + 2) + 1) (X r.succ) j < 2 ^ w :=
      bX r.succ (⟨j, by omega⟩ : Fin (n + 1))
    have h2 : configField (w * (k + 2) + 1) (Zres r) j < 2 ^ w := bZres r (⟨j, hj⟩ : Fin n)
    have h3 : 0 < (2 : ℕ) ^ w := Nat.two_pow_pos w
    omega
  · intro r
    rw [show (cs j).regs r = configField (w * (k + 2) + 1) (X r.succ) j from hregv ⟨j, by omega⟩ r]
    exact hE r ⟨j, hj⟩
  · exact fun r => bRes r ⟨j, hj⟩
  · intro p hA1
    dsimp only at hA1
    rcases htgt (.inl p) with hzero | hfit
    · rw [hzero] at hA1; simp [configField] at hA1
    · exact hfit
  · intro p hZ1
    dsimp only at hZ1
    rcases htgt (.inr p) with hzero | hfit
    · rw [hzero] at hZ1; simp [configField] at hZ1
    · exact hfit
  · exact (hfitcs (j + 1)).1
  · exact (hfitcs (j + 1)).2

/-- **Completeness of the global system.** -/
theorem globalConditionsK_complete (hlen : P.length < 2 ^ w)
    (hmask : Nat.IsBinarySubmask R (guardMask (w * (k + 2)) (n + 1)))
    (hstep : ∀ i < n, EncodedStep P w (configField (w * (k + 2) + 1) R i)
      (configField (w * (k + 2) + 1) R (i + 1))) :
    ∃ (X : Fin (k + 2) → ℕ) (S : Fin P.length ⊕ Fin P.length → ℕ)
      (Res Zres : Fin (k + 1) → ℕ), GlobalConditionsK P w n R X S Res Zres := by
  have hwW : w ≤ w * (k + 2) + 1 := by nlinarith
  have h1W : 1 ≤ w * (k + 2) + 1 := by omega
  have hwlt : (2 : ℕ) ^ w < 2 ^ (w * (k + 2) + 1) := two_pow_lt_block w k
  obtain ⟨hRlt, hRblk⟩ := isBinarySubmask_guardMask_iff.mp hmask
  have hRlt' : R < (2 ^ (w * (k + 2) + 1)) ^ (n + 1) := hRlt
  set cs : ℕ → Config (k + 1) :=
    fun i => decodeConfig w (configField (w * (k + 2) + 1) R i) with hcs
  have hblkR : ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) R i < 2 ^ (w * (k + 2)) :=
    fun i => hRblk i i.isLt
  have hfitcs : ∀ i, FitsConfig w (cs i) := fun _ => fits_decodeConfig
  have hcode : ∀ i : Fin (n + 1), configCode w (cs i) = configField (w * (k + 2) + 1) R i :=
    fun i => configCode_decodeConfig (by simpa using hblkR i)
  have hstep' : ∀ i < n,
      EncodedStep P w (configCode w (cs i)) (configCode w (cs (i + 1))) := by
    intro i hi
    rw [show configCode w (cs i) = configField (w * (k + 2) + 1) R i from hcode ⟨i, by omega⟩,
      show configCode w (cs (i + 1)) = configField (w * (k + 2) + 1) R (i + 1) from
        hcode ⟨i + 1, by omega⟩]
    exact hstep i hi
  obtain ⟨A, Z, res, hbs⟩ := (blockStepK_iff P w n cs hfitcs).mp hstep'
  have hbs' : ∀ i : Fin n, BlockStepK P w (cs (i : ℕ)).pc (cs ((i : ℕ) + 1)).pc
      (cs (i : ℕ)).regs (cs ((i : ℕ) + 1)).regs (res (i : ℕ)) (A (i : ℕ)) (Z (i : ℕ)) :=
    fun i => hbs i i.isLt
  -- the lane family and the selector family
  set lane : Fin (k + 2) → Fin (n + 1) → ℕ :=
    fun j i => (@Fin.cons (k + 1) (fun _ => ℕ) (cs (i : ℕ)).pc (cs (i : ℕ)).regs) j with hlane
  have hlaneb : ∀ (j : Fin (k + 2)) (i : Fin (n + 1)), lane j i < 2 ^ w := by
    intro j i
    refine Fin.cases ?_ ?_ j
    · simpa [hlane] using (hfitcs (i : ℕ)).1
    · intro r; simpa [hlane] using (hfitcs (i : ℕ)).2 r
  have hlane0 : ∀ i : Fin (n + 1), lane 0 i = (cs (i : ℕ)).pc := fun i => by simp [hlane]
  have hlaneS : ∀ (r : Fin (k + 1)) (i : Fin (n + 1)),
      lane r.succ i = (cs (i : ℕ)).regs r := fun r i => by simp [hlane]
  set selv : Fin P.length ⊕ Fin P.length → Fin n → ℕ :=
    Sum.elim (fun p i => A (i : ℕ) p) (fun p i => Z (i : ℕ) p) with hselv
  have hone : ∀ i : Fin n, (∑ c : Fin P.length ⊕ Fin P.length, selv c i) = 1 := by
    intro i
    calc (∑ c : Fin P.length ⊕ Fin P.length, selv c i)
        = (∑ p : Fin P.length, A (i : ℕ) p) + ∑ p : Fin P.length, Z (i : ℕ) p :=
          Fintype.sum_sum_type (fun c => selv c i)
      _ = ∑ p : Fin P.length, (A (i : ℕ) p + Z (i : ℕ) p) := Finset.sum_add_distrib.symm
      _ = 1 := (hbs' i).1
  have hbnd : ∀ (c : Fin P.length ⊕ Fin P.length) (i : Fin n), selv c i < 2 := by
    intro c i
    have hle : selv c i ≤ ∑ c' : Fin P.length ⊕ Fin P.length, selv c' i :=
      Finset.single_le_sum (f := fun c' => selv c' i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c)
    rw [hone i] at hle
    omega
  have hbitEq : bitMaskAt (w * (k + 2) + 1) n
      = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 1) := by
    rw [fieldsCode_const]; simp [bitMaskAt]
  have hlaneEq : laneMaskAt (w * (k + 2) + 1) w n
      = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 2 ^ w - 1) :=
    (fieldsCode_const _ _).symm
  have hmod : ∀ j : Fin (k + 2),
      (fieldsCode (w * (k + 2) + 1) (lane j)) % (2 ^ (w * (k + 2) + 1)) ^ n
        = fieldsCode (w * (k + 2) + 1) (fun i : Fin n => lane j i.castSucc) :=
    fun j => fieldsCode_mod_pow (fun i => lt_trans (hlaneb j i) hwlt)
  have hdiv : ∀ j : Fin (k + 2),
      (fieldsCode (w * (k + 2) + 1) (lane j)) / 2 ^ (w * (k + 2) + 1)
        = fieldsCode (w * (k + 2) + 1) (fun i : Fin n => lane j i.succ) :=
    fun j => fieldsCode_div _ _ (lt_trans (hlaneb j 0) hwlt)
  -- the zero residual, blockwise
  have hzsum : ∀ (r : Fin (k + 1)) (i : Fin n),
      (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) ≤ 1 :=
    fun r i => (subSum_le_one (fun p => Instr.lossAt_le_one r _) (hbs' i).1).2
  have hzres : ∀ (r : Fin (k + 1)) (i : Fin n),
      (cs (i : ℕ)).regs r
        + (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) * (2 ^ w - 1)
        + ((2 ^ w - 1) - ((cs (i : ℕ)).regs r
          + (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) * (2 ^ w - 1)))
      = 2 ^ w - 1 := by
    intro r i
    have h1 : (cs (i : ℕ)).regs r < 2 ^ w := (hfitcs (i : ℕ)).2 r
    have h2 := hzsum r i
    rcases (by omega : (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) = 0
        ∨ (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) = 1) with h | h
    · rw [h]; omega
    · rw [h, (hbs' i).2.2.2.2.2.1 r h]; omega
  refine ⟨fun j => fieldsCode (w * (k + 2) + 1) (lane j),
    fun c => fieldsCode (w * (k + 2) + 1) (selv c),
    fun r => fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => res (i : ℕ) r),
    fun r => fieldsCode (w * (k + 2) + 1) (fun i : Fin n =>
      (2 ^ w - 1) - ((cs (i : ℕ)).regs r
        + (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) * (2 ^ w - 1))),
    hlen, fun j => laneOfAt hwW _ (hlaneb j), ?_, fun c => bitOfAt h1W _ (hbnd c), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `R` is the scaled sum of its lanes
    have h1 : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin (n + 1) => configField (w * (k + 2) + 1) R i) = R :=
      fieldsCode_configField hRlt'
    calc R = fieldsCode (w * (k + 2) + 1) (fun i : Fin (n + 1) => configCode w (cs (i : ℕ))) := by
          rw [← h1]
          exact congrArg _ (funext fun i => (hcode i).symm)
      _ = ∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * fieldsCode (w * (k + 2) + 1) (lane j) :=
          fieldsCode_configCode_eq_lanes w (fun i : Fin (n + 1) => cs (i : ℕ))
  · -- the branches partition every block
    dsimp only
    rw [fieldsCode_sum (w * (k + 2) + 1) Finset.univ selv, hbitEq]
    exact congrArg _ (funext hone)
  · -- program-counter agreement
    dsimp only
    rw [hmod 0, fieldsCode_sum_smul]
    refine congrArg _ (funext fun i => ?_)
    calc lane 0 i.castSucc = (cs (i : ℕ)).pc := hlane0 i.castSucc
      _ = ∑ p : Fin P.length, (p : ℕ) * (A (i : ℕ) p + Z (i : ℕ) p) := (hbs' i).2.1
      _ = ∑ p : Fin P.length, ((p : ℕ) * A (i : ℕ) p + (p : ℕ) * Z (i : ℕ) p) :=
          Finset.sum_congr rfl fun p _ => Nat.mul_add _ _ _
      _ = (∑ p : Fin P.length, (p : ℕ) * A (i : ℕ) p)
            + ∑ p : Fin P.length, (p : ℕ) * Z (i : ℕ) p := Finset.sum_add_distrib
      _ = ∑ c : Fin P.length ⊕ Fin P.length, branchIdx P c * selv c i :=
          (Fintype.sum_sum_type (fun c => branchIdx P c * selv c i)).symm
  · -- the jump
    dsimp only
    rw [hdiv 0, fieldsCode_sum_smul]
    refine congrArg _ (funext fun i => ?_)
    calc lane 0 i.succ = (cs ((i : ℕ) + 1)).pc := hlane0 i.succ
      _ = ∑ p : Fin P.length, ((P.get p).jumpPos * A (i : ℕ) p
            + (P.get p).jumpZero * Z (i : ℕ) p) := (hbs' i).2.2.1
      _ = (∑ p : Fin P.length, (P.get p).jumpPos * A (i : ℕ) p)
            + ∑ p : Fin P.length, (P.get p).jumpZero * Z (i : ℕ) p := Finset.sum_add_distrib
      _ = ∑ c : Fin P.length ⊕ Fin P.length, branchTgt P c * selv c i :=
          (Fintype.sum_sum_type (fun c => branchTgt P c * selv c i)).symm
  · -- the register updates
    intro r
    dsimp only
    rw [hdiv r.succ, hmod r.succ, fieldsCode_sum_smul, fieldsCode_sum_smul, fieldsCode_add,
      fieldsCode_add]
    refine congrArg _ (funext fun i => ?_)
    rw [hlaneS r i.succ, hlaneS r i.castSucc]
    exact (hbs' i).2.2.2.1 r
  · -- only a decrement takes a zero branch
    intro p hp
    dsimp only
    have hz : ∀ i : Fin n, Z (i : ℕ) p = 0 := by
      intro i
      have := (hbs' i).2.2.2.2.1 p
      omega
    rw [show selv (.inr p) = (fun _ : Fin n => 0) from funext hz]
    simp
  · -- the zero branch
    intro r
    dsimp only
    rw [hmod r.succ, fieldsCode_sum_smul, Nat.mul_comm (fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => ∑ p : Fin P.length,
          (P.get p).lossAt r * selv (.inr p) i)) (2 ^ w - 1),
      fieldsCode_smul, fieldsCode_add, fieldsCode_add, hlaneEq]
    refine congrArg _ (funext fun i => ?_)
    rw [hlaneS r i.castSucc, Nat.mul_comm (2 ^ w - 1)]
    exact hzres r i
  · intro r
    exact laneOfAt hwW _ fun i => by have := (hfitcs (i : ℕ)).2 r; omega
  · -- the positive residuals
    intro r
    dsimp only
    rw [hmod r.succ, fieldsCode_sum_smul, fieldsCode_add]
    refine congrArg _ (funext fun i => ?_)
    rw [hlaneS r i.castSucc]
    exact (hbs' i).2.2.2.2.2.2.1 r
  · intro r
    exact laneOfAt hwW _ fun i => (hbs' i).2.2.2.2.2.2.2.1 r
  · -- each selected target fits
    intro c
    dsimp only
    by_cases hall : ∀ i : Fin n, selv c i = 0
    · left
      rw [show selv c = (fun _ : Fin n => 0) from funext hall]
      simp
    · right
      push_neg at hall
      obtain ⟨i, hi⟩ := hall
      have h1 : selv c i = 1 := by have := hbnd c i; omega
      cases c with
      | inl p => exact (hbs' i).2.2.2.2.2.2.2.2.1 p h1
      | inr p => exact (hbs' i).2.2.2.2.2.2.2.2.2.1 p h1

/-- **The global equivalence, for an arbitrary program on `k + 1` registers.** -/
theorem globalConditionsK_iff (P : Program (k + 1)) (w n R : ℕ) :
    (P.length < 2 ^ w ∧ Nat.IsBinarySubmask R (guardMask (w * (k + 2)) (n + 1)) ∧
        ∀ i < n, EncodedStep P w (configField (w * (k + 2) + 1) R i)
          (configField (w * (k + 2) + 1) R (i + 1))) ↔
      ∃ (X : Fin (k + 2) → ℕ) (S : Fin P.length ⊕ Fin P.length → ℕ)
        (Res Zres : Fin (k + 1) → ℕ), GlobalConditionsK P w n R X S Res Zres := by
  constructor
  · rintro ⟨hlen, hmask, hstep⟩
    exact globalConditionsK_complete hlen hmask hstep
  · rintro ⟨_, _, _, _, h⟩
    exact globalConditionsK_sound h

end RegisterMachine

end Hilbert10

end SourceSelectorRegsGlobal

/- SelectorRegsDioph.lean -/
section SourceSelectorRegsDioph

namespace Hilbert10

namespace RegisterMachine

variable {α : Type} {k : ℕ}

/-- The witness block: the lanes, the branch selectors, the two residual families, and the
geometric sum. -/
abbrev RegsWitness (P : Program (k + 1)) :=
  Fin (k + 2) ⊕ (Fin P.length ⊕ Fin P.length) ⊕ Fin (k + 1) ⊕ Fin (k + 1) ⊕ Unit

namespace RegsWitness

/-- Lane `j`. -/
abbrev lane {P : Program (k + 1)} (j : Fin (k + 2)) : RegsWitness P := .inl j
/-- Branch selector `c`. -/
abbrev sel {P : Program (k + 1)} (c : Fin P.length ⊕ Fin P.length) : RegsWitness P :=
  .inr (.inl c)
/-- Register `r`'s positive residual. -/
abbrev pos {P : Program (k + 1)} (r : Fin (k + 1)) : RegsWitness P := .inr (.inr (.inl r))
/-- Register `r`'s zero residual. -/
abbrev zero {P : Program (k + 1)} (r : Fin (k + 1)) : RegsWitness P :=
  .inr (.inr (.inr (.inl r)))
/-- The geometric sum. -/
abbrev geo {P : Program (k + 1)} : RegsWitness P := .inr (.inr (.inr (.inr ())))

end RegsWitness

open RegsWitness in
/-- The body under the witnesses: the geometric sum is pinned, and the rest is
`GlobalConditionsK` verbatim. -/
def regsBody (P : Program (k + 1)) (N W R : ExpTerm α) :
    Set ((α ⊕ RegsWitness P) → ℕ) :=
  {u | u (.inr geo) * 2 ^ ((W.map Sum.inl).eval u * (k + 2) + 1) + 1
        = u (.inr geo)
          + (2 ^ ((W.map Sum.inl).eval u * (k + 2) + 1)) ^ (N.map Sum.inl).eval u ∧
      GlobalConditionsK P ((W.map Sum.inl).eval u) ((N.map Sum.inl).eval u)
        ((R.map Sum.inl).eval u) (fun j => u (.inr (lane j))) (fun c => u (.inr (sel c)))
        (fun r => u (.inr (pos r))) (fun r => u (.inr (zero r)))}

open RegsWitness in
theorem expDioph_regsBody (P : Program (k + 1)) (N W R : ExpTerm α) :
    ExpDioph (regsBody P N W R) := by
  set W' : ExpTerm (α ⊕ RegsWitness P) := W.map Sum.inl with hW'
  set N' : ExpTerm (α ⊕ RegsWitness P) := N.map Sum.inl with hN'
  set R' : ExpTerm (α ⊕ RegsWitness P) := R.map Sum.inl with hR'
  set pw : ExpTerm (α ⊕ RegsWitness P) := .pow (.const 2) W' with hpw
  set B : ExpTerm (α ⊕ RegsWitness P) :=
    .pow (.const 2) (.add (.mul W' (.const (k + 2))) (.const 1)) with hB
  set Bn : ExpTerm (α ⊕ RegsWitness P) := .pow B N' with hBn
  set vX : Fin (k + 2) → ExpTerm (α ⊕ RegsWitness P) :=
    fun j => .var (.inr (lane j)) with hvX
  set vS : Fin P.length ⊕ Fin P.length → ExpTerm (α ⊕ RegsWitness P) :=
    fun c => .var (.inr (sel c)) with hvS
  set vRes : Fin (k + 1) → ExpTerm (α ⊕ RegsWitness P) :=
    fun r => .var (.inr (pos r)) with hvRes
  set vZres : Fin (k + 1) → ExpTerm (α ⊕ RegsWitness P) :=
    fun r => .var (.inr (zero r)) with hvZres
  set vG : ExpTerm (α ⊕ RegsWitness P) := .var (.inr geo) with hvG
  set laneN : ExpTerm (α ⊕ RegsWitness P) := .mul (.sub pw (.const 1)) vG with hlaneN
  set laneS : ExpTerm (α ⊕ RegsWitness P) :=
    .mul (.sub pw (.const 1)) (.add (.const 1) (.mul B vG)) with hlaneS
  -- the conditions, assembled from the last one back
  have c14 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ c, u (.inr (sel c)) = 0 ∨ branchTgt P c < 2 ^ W'.eval u} :=
    ExpDioph.fin_and fun c =>
      ExpDioph.or (ExpDioph.of_eq (s := vS c) (t := .const 0))
        (ExpDioph.of_lt (s := .const (branchTgt P c)) (t := pw))
  have c13 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, Nat.IsBinarySubmask (u (.inr (pos r))) (laneN.eval u)} :=
    ExpDioph.fin_and fun r => ExpDioph.of_isBinarySubmask (vRes r) laneN
  have c12 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, (ExpTerm.mod (vX r.succ) Bn).eval u
        = (ExpTerm.add (vRes r) (ExpTerm.sumTerm fun p : Fin P.length =>
            .mul (.const ((P.get p).lossAt r)) (vS (.inl p)))).eval u} :=
    ExpDioph.fin_and fun r => ExpDioph.of_eq
      (s := .mod (vX r.succ) Bn)
      (t := .add (vRes r) (ExpTerm.sumTerm fun p : Fin P.length =>
        .mul (.const ((P.get p).lossAt r)) (vS (.inl p))))
  have c11 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, Nat.IsBinarySubmask (u (.inr (zero r))) (laneN.eval u)} :=
    ExpDioph.fin_and fun r => ExpDioph.of_isBinarySubmask (vZres r) laneN
  have c10 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, (ExpTerm.add (.add (.mod (vX r.succ) Bn)
          (.mul (ExpTerm.sumTerm fun p : Fin P.length =>
            .mul (.const ((P.get p).lossAt r)) (vS (.inr p))) (.sub pw (.const 1))))
        (vZres r)).eval u = laneN.eval u} :=
    ExpDioph.fin_and fun r => ExpDioph.of_eq
      (s := .add (.add (.mod (vX r.succ) Bn)
        (.mul (ExpTerm.sumTerm fun p : Fin P.length =>
          .mul (.const ((P.get p).lossAt r)) (vS (.inr p))) (.sub pw (.const 1)))) (vZres r))
      (t := laneN)
  have c9 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ p, (P.get p).branches = 0 → u (.inr (sel (.inr p))) = 0} :=
    ExpDioph.fin_and fun p => by
      by_cases hp : (P.get p).branches = 0
      · exact (ExpDioph.of_eq (s := vS (.inr p)) (t := .const 0)).congr fun u => by
          simp only [Set.mem_setOf_eq, hvS, ExpTerm.eval]
          exact ⟨fun h _ => h, fun h => h hp⟩
      · exact ExpDioph.of_true.congr fun u => by
          simp only [Set.mem_univ, true_iff]
          exact fun h => absurd h hp
  have c8 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, (ExpTerm.add (.div (vX r.succ) B) (ExpTerm.sumTerm fun p : Fin P.length =>
          .mul (.const ((P.get p).lossAt r)) (vS (.inl p)))).eval u
        = (ExpTerm.add (.mod (vX r.succ) Bn) (ExpTerm.sumTerm fun p : Fin P.length =>
          .mul (.const ((P.get p).gainAt r)) (vS (.inl p)))).eval u} :=
    ExpDioph.fin_and fun r => ExpDioph.of_eq
      (s := .add (.div (vX r.succ) B) (ExpTerm.sumTerm fun p : Fin P.length =>
        .mul (.const ((P.get p).lossAt r)) (vS (.inl p))))
      (t := .add (.mod (vX r.succ) Bn) (ExpTerm.sumTerm fun p : Fin P.length =>
        .mul (.const ((P.get p).gainAt r)) (vS (.inl p))))
  have c7 := ExpDioph.and (ExpDioph.of_eq (s := .div (vX 0) B)
    (t := ExpTerm.sumTerm fun c => .mul (.const (branchTgt P c)) (vS c)))
    (ExpDioph.and c8 (ExpDioph.and c9 (ExpDioph.and c10
      (ExpDioph.and c11 (ExpDioph.and c12 (ExpDioph.and c13 c14))))))
  have c6 := ExpDioph.and (ExpDioph.of_eq (s := .mod (vX 0) Bn)
    (t := ExpTerm.sumTerm fun c => .mul (.const (branchIdx P c)) (vS c))) c7
  have c5 := ExpDioph.and
    (ExpDioph.of_eq (s := ExpTerm.sumTerm fun c => vS c) (t := vG)) c6
  have c4 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ c, Nat.IsBinarySubmask (u (.inr (sel c))) (vG.eval u)} :=
    ExpDioph.fin_and fun c => ExpDioph.of_isBinarySubmask (vS c) vG
  have c3 := ExpDioph.and (ExpDioph.of_eq (s := R')
    (t := ExpTerm.sumTerm fun j : Fin (k + 2) =>
      .mul (.pow pw (.const (j : ℕ))) (vX j))) (ExpDioph.and c4 c5)
  have c2 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ j, Nat.IsBinarySubmask (u (.inr (lane j))) (laneS.eval u)} :=
    ExpDioph.fin_and fun j => ExpDioph.of_isBinarySubmask (vX j) laneS
  have c1 := ExpDioph.and (ExpDioph.of_lt (s := .const P.length) (t := pw))
    (ExpDioph.and c2 c3)
  have c0 := ExpDioph.and
    (ExpDioph.of_eq (s := .add (.mul vG B) (.const 1)) (t := .add vG Bn)) c1
  refine ExpDioph.congr c0 ?_
  intro u
  have hb : (2 : ℕ) ≤ 2 ^ (W'.eval u * (k + 2) + 1) := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (W'.eval u * (k + 2) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, regsBody, GlobalConditionsK, laneMaskAt,
    bitMaskAt, geom_succ, hlaneN, hlaneS, hpw, hB, hBn, hvX, hvS, hvRes, hvZres, hvG,
    hW', hN', hR', ExpTerm.eval, ExpTerm.eval_sumTerm]
  constructor
  · rintro ⟨hpin, rest⟩
    have hG := geom_unique hb hpin
    refine ⟨hpin, ?_⟩
    rw [← hG]
    exact rest
  · rintro ⟨hpin, rest⟩
    have hG := geom_unique hb hpin
    refine ⟨hpin, ?_⟩
    rw [← hG] at rest
    exact rest

open RegsWitness in
/-- **The obligation, for every program on `k + 1` registers.** -/
theorem expDioph_stepBundle_regs (P : Program (k + 1)) (N W R : ExpTerm α) :
    ExpDioph (StepBundle P N W R) := by
  refine ExpDioph.congr (ExpDioph.ex (expDioph_regsBody P N W R)) fun v => ?_
  simp only [StepBundle, regsBody, Set.mem_setOf_eq, ExpTerm.eval_map, Sum.elim_comp_inl,
    Sum.elim_inr, show k + 1 + 1 = k + 2 from rfl]
  rw [globalConditionsK_iff]
  constructor
  · rintro ⟨u, _, h⟩
    exact ⟨fun j => u (lane j), fun c => u (sel c), fun r => u (pos r), fun r => u (zero r), h⟩
  · rintro ⟨X, S, Res, Zres, h⟩
    refine ⟨Sum.elim X (Sum.elim S (Sum.elim Res (Sum.elim Zres
      (fun _ => geom (2 ^ (W.eval v * (k + 2) + 1)) (N.eval v))))), geom_spec _ _, h⟩

/-- **`Aggregation` at every register count.** -/
theorem aggregation_succ (k : ℕ) : Aggregation (k + 1) :=
  fun P N W R => expDioph_stepBundle_regs P N W R

/-- **Acceptance by any register machine is Diophantine**, unconditionally. -/
theorem expDioph_accepts_regs (P : Program (k + 1)) (X Y : ExpTerm α) :
    ExpDioph {v : α → ℕ | Accepts P (X.eval v) (Y.eval v)} :=
  expDioph_accepts (aggregation_succ k) P X Y

theorem dioph_accepts_regs (P : Program (k + 1)) (X Y : ExpTerm α) :
    Dioph {v : α → ℕ | Accepts P (X.eval v) (Y.eval v)} :=
  (expDioph_accepts_regs P X Y).dioph

end RegisterMachine

end Hilbert10

end SourceSelectorRegsDioph
