/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.TwoExponentialRules
import ObservationBoundary.Meta.MatrixTermination.ArcticStringRemoval

set_option autoImplicit false

/-!
# Examples for the conditions of the theorems

Three examples show the need for a condition. Weak comparisons of both rules permit an exponential function for a letter.
An exponential interpretation that orients both rules can differ from a polynomial at the argument zero. A strict
comparison by an arctic interpretation with finite vectors can be lost behind a letter.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Polynomial Filter

/-! ## The strict comparison -/

/-- The function `2 ^ n` for one letter and the identity for all other letters. -/
def expAt (j a n : ℕ) : ℕ := if a = j then 2^n else n

/-- Weak comparisons alone permit an exponential letter: both rules keep their values, and the letter `j` has no
polynomial for large arguments. -/
theorem weak_exp_letter (j : ℕ) (hj : 2 ≤ j) (E : Eqs) :
    (∀ a, StrictMono (expAt j a) ∧ IsExp (expAt j a)) ∧
    (∀ ρ ∈ tieSys E, ∀ n, wval (expAt j) ρ.1 n = wval (expAt j) ρ.2 n) ∧
    ¬ Pol (expAt j j) := by
  have hs : ∀ a, StrictMono (expAt j a) ∧ IsExp (expAt j a) := by
    intro a
    by_cases h : a = j
    · have eq : expAt j a = fun n => 2^n := funext fun n => if_pos h
      rw [eq]
      exact ⟨fun _ _ h' => Nat.pow_lt_pow_right (by decide) h', (IsExp.const 2).pow IsExp.id⟩
    · have eq : expAt j a = fun n => n := funext fun n => if_neg h
      rw [eq]
      exact ⟨strictMono_id, IsExp.id⟩
  refine ⟨hs, ?_, ?_⟩
  · intro ρ hr n
    have e0 : ∀ x, expAt j 0 x = x := fun _ => if_neg (by omega)
    have e1 : ∀ x, expAt j 1 x = x := fun _ => if_neg (by omega)
    have e := wval_unk (fun a => (hs a).1) e0 e1
    have eq := unk_ties (twice_pure E)
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [e _ n, e (tie1 (twice E)).2 n, eq.1]
    · rcases List.mem_singleton.mp hr with rfl
      rw [e _ n, e (tie2 (twice E)).2 n, eq.2]
  · intro hp
    obtain ⟨c, hc⟩ := hp.up
    obtain ⟨N, hN⟩ := eventually_atTop.mp hc
    obtain ⟨n, hn, hlt⟩ := exists_pow_le_two_pow (c+1) (max 2 N)
    have ha := hN n (by omega)
    simp only [expAt, if_true] at ha
    exact (Nat.pow_lt_pow_right (by omega : 1 < n) (Nat.lt_succ_self c)).not_ge (hlt.trans ha)

/-- The strict comparison is needed in Lemma 7.18 of the paper. Without it a letter of the rules can have
the function `2 ^ n`. -/
theorem weak_not_sufficient :
    ∃ f : ℕ → ℕ → ℕ, (∀ a, StrictMono (f a) ∧ IsExp (f a)) ∧
    (∀ ρ ∈ tieSys ([], []), ∀ n, wval f ρ.2 n ≤ wval f ρ.1 n) ∧
    (∃ ρ ∈ tieSys ([], []), (4:ℕ) ∈ ρ.1) ∧ ¬ Pol (f 4) := by
  obtain ⟨a, b, c⟩ := weak_exp_letter 4 (by decide) ([], [])
  exact ⟨expAt 4, a, fun ρ h n => (b ρ h n).symm.le, ⟨tie1 (twice ([], [])), List.mem_cons_self, by decide⟩, c⟩

/-! ## The argument zero -/

section Bump

set_option exponentiation.threshold 2000

def bumpN (x : ℕ) : ℕ := 2*x + 2 + 0^x

def bumpTriple (x : ℕ) : ℕ := bumpN (bumpN (bumpN x))

theorem bumpN_strictMono : StrictMono bumpN := by
  intro x y h
  cases x with
  | zero =>
    have hp : y ≠ 0 := by omega
    simp only [bumpN, Nat.mul_zero, pow_zero, zero_pow hp]
    omega
  | succ k =>
    have hp : y ≠ 0 := by omega
    simp only [bumpN, zero_pow hp, zero_pow (Nat.succ_ne_zero k)]
    omega

theorem bumpN_tail (n : ℕ) (hn : n ≠ 0) : bumpN n = 2*n+2 := by
  simp [bumpN, zero_pow hn]

theorem bumpTriple_tail (n : ℕ) (hn : n ≠ 0) : bumpTriple n = 8*n+14 := by
  unfold bumpTriple
  rw [bumpN_tail n hn, bumpN_tail (2*n+2) (by omega), bumpN_tail (2*(2*n+2)+2) (by omega)]
  omega

theorem bumpN_not_poly : ¬ IsPoly bumpN := by
  rintro ⟨p, hp⟩
  have hEq : p = (2 * X + 2 : ℝ[X]) := by
    refine eq_of_infinite_eval_eq _ _
      (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ)) (fun a b hab => ?_) fun n => ?_)
    · have he : a + 1 = b + 1 := Nat.cast_injective (R := ℝ) hab
      omega
    · show p.eval ((↑(n+1:ℕ)):ℝ) = (2 * X + 2 : ℝ[X]).eval ((↑(n+1:ℕ)):ℝ)
      rw [← hp, bumpN_tail _ (Nat.succ_ne_zero n)]
      norm_num
  have he := hp 0
  rw [hEq] at he
  norm_num [bumpN] at he

def bumpVal : ℕ → ℕ → ℕ
  | 0 => fun n => 65536*n
  | 1 => fun n => 2*n
  | 2 => fun n => n
  | 3 => fun n => n^2
  | 4 => bumpN
  | _ => fun n => n

theorem bumpVal_facts (i : ℕ) : StrictMono (bumpVal i) ∧ IsExp (bumpVal i) := by
  match i with
  | 0 => exact ⟨fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 65536), (IsExp.const 65536).mul IsExp.id⟩
  | 1 => exact ⟨fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2), (IsExp.const 2).mul IsExp.id⟩
  | 2 => exact ⟨strictMono_id, IsExp.id⟩
  | 3 => exact ⟨fun _ _ h => Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0), IsExp.id.pow (IsExp.const 2)⟩
  | 4 => exact ⟨bumpN_strictMono, (((IsExp.const 2).mul IsExp.id).add (IsExp.const 2)).add ((IsExp.const 0).pow IsExp.id)⟩
  | _+5 => exact ⟨strictMono_id, IsExp.id⟩

def bumpCommon (x : ℕ) : ℕ := 2^1152 * x^256

theorem bumpCommon_strictMono : StrictMono bumpCommon := fun _ _ h =>
  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide : (256:ℕ) ≠ 0))
    (Nat.pow_pos (by decide : 0 < 2))

theorem bump_wval_append {f : ℕ → ℕ → ℕ} (u v : List ℕ) (x : ℕ) :
    wval f (u++v) x = wval f u (wval f v x) := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (f a) ih

def bumpPre0 : List ℕ := [3, 0, 0, 2, 0, 0, 3, 2, 3, 0, 0, 2, 0, 0, 3, 2, 0, 0, 3, 3, 2, 2, 3, 3, 2, 2]

theorem bumpPre0_eq (n : ℕ) : wval bumpVal bumpPre0 n = bumpCommon n := by
  simp only [bumpPre0, wval, bumpVal, bumpCommon]
  ring

def bumpPre1 : List ℕ := [3, 2, 3, 2, 3, 2, 3, 2, 3, 3, 1, 1, 2, 2, 3, 3, 1, 1, 2, 2, 1, 1]

theorem bumpPre1_eq (n : ℕ) : wval bumpVal bumpPre1 n = bumpCommon n := by
  simp only [bumpPre1, wval, bumpVal, bumpCommon]
  ring

def bumpPre2 : List ℕ := [2, 2, 3, 3, 2, 2, 3, 3, 3, 1, 1, 2, 1, 1, 3, 2, 3, 1, 1, 2, 1, 1, 3, 2, 1, 1]

theorem bumpPre2_eq (n : ℕ) : wval bumpVal bumpPre2 n = bumpCommon n := by
  simp only [bumpPre2, wval, bumpVal, bumpCommon]
  ring

def bumpPre3 : List ℕ := [0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 3, 3, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 3, 3, 0, 0, 3, 2, 3, 2, 3, 2, 3, 2]

theorem bumpPre3_eq (n : ℕ) : wval bumpVal bumpPre3 n = bumpCommon n := by
  simp only [bumpPre3, wval, bumpVal, bumpCommon]
  ring

theorem bumpTriple_lt (n : ℕ) : bumpTriple (2*n) < 2*bumpTriple n := by
  by_cases hn : n=0
  · subst n; decide
  rw [bumpTriple_tail _ (by omega), bumpTriple_tail _ hn]
  omega

theorem bump_orients (r : List ℕ × List ℕ) (hr : r ∈ tieSys ([], [])) (n : ℕ) :
    wval bumpVal r.2 n < wval bumpVal r.1 n := by
  have hs : tieSys ([], []) = [(bumpPre0 ++ [1, 4, 4, 4], bumpPre1 ++ [4, 4, 4, 1]),
      (bumpPre2 ++ [1, 4, 4, 4], bumpPre3 ++ [4, 4, 4, 1])] := by decide
  rw [hs] at hr
  have x1 : wval bumpVal [4, 4, 4, 1] n = bumpTriple (2*n) := rfl
  have x2 : wval bumpVal [1, 4, 4, 4] n = 2*bumpTriple n := rfl
  rcases List.mem_cons.mp hr with rfl | hr
  · simp only [bump_wval_append, bumpPre1_eq, bumpPre0_eq, x1, x2]
    exact bumpCommon_strictMono (bumpTriple_lt n)
  · rcases List.mem_singleton.mp hr with rfl
    simp only [bump_wval_append, bumpPre3_eq, bumpPre2_eq, x1, x2]
    exact bumpCommon_strictMono (bumpTriple_lt n)

/-- All arguments. An exponential interpretation orients both rules, and the function of one letter is no
polynomial on the set of all natural numbers. So the polynomials exist for large arguments only. -/
theorem exp_not_poly_everywhere : ∃ f : ℕ → ℕ → ℕ, (∀ a, StrictMono (f a) ∧ IsExp (f a)) ∧
    (∀ r ∈ tieSys ([], []), ∀ n, wval f r.2 n < wval f r.1 n) ∧
    (∃ r ∈ tieSys ([], []), (4:ℕ) ∈ r.1) ∧ ¬IsPoly (f 4) := by
  refine ⟨bumpVal, bumpVal_facts, bump_orients, ⟨tie1 (twice ([], [])), List.mem_cons_self, ?_⟩, bumpN_not_poly⟩
  decide

end Bump

/-! ## Arctic interpretations and contexts -/

section Lossy

open ArcticInterpretation

/-- An arctic interpretation of dimension one with matrices `⊥` and vectors `2` and `1`. -/
def lossyArc : ArcticInterpretation ℤ 1 where
  mat := fun _ => Matrix.of fun _ _ => ⊥
  const := fun a _ => if a = 0 then (↑(2:ℤ) : WithBot ℤ) else (↑(1:ℤ) : WithBot ℤ)

theorem lossyArc_wconst (a : ℕ) (w : List ℕ) :
    lossyArc.wconst (a :: w) = lossyArc.const a := by
  have zero : avec (lossyArc.mat a) (lossyArc.wconst w) = ⊥ := by
    funext i
    refine le_bot_iff.mp (avec_le (fun j => ?_))
    change (⊥ : WithBot ℤ) + lossyArc.wconst w j ≤ ⊥
    rw [WithBot.bot_add]
  rw [wconst, zero]
  exact sup_eq_right.mpr bot_le

theorem lossyArc_wmat (a : ℕ) (w : List ℕ) (i j : Fin 1) :
    lossyArc.wmat (a :: w) i j = ⊥ := by
  rw [wmat]
  refine le_bot_iff.mp (amul_le (fun k => ?_))
  change (⊥ : WithBot ℤ) + lossyArc.wmat w k j ≤ ⊥
  rw [WithBot.bot_add]

/-- Contexts. The rule `0 → 1` is oriented strictly and the rule `2 1 → 2 0` weakly, but the strict
comparison is lost behind the letter `2`. -/
theorem lossyArc_facts :
    (∀ a, 0 ≤ lossyArc.const a 0) ∧
    lossyArc.Strict [0] [1] ∧ lossyArc.Weak [2, 1] [2, 0] ∧ ¬lossyArc.Strict [2, 0] [2, 1] := by
  refine ⟨?_, ⟨fun i j => Or.inr ⟨lossyArc_wmat .., lossyArc_wmat ..⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro a
    change (0 : WithBot ℤ) ≤ if a = 0 then ↑(2:ℤ) else ↑(1:ℤ)
    rw [← WithBot.coe_zero]
    split <;> exact WithBot.coe_le_coe.mpr (by norm_num)
  · intro i
    left
    rw [lossyArc_wconst, lossyArc_wconst]
    change (↑(1 : ℤ) : WithBot ℤ) < ↑(2 : ℤ)
    exact WithBot.coe_lt_coe.mpr (by norm_num)
  · intro i j
    rw [lossyArc_wmat, lossyArc_wmat]
  · intro i
    rw [lossyArc_wconst, lossyArc_wconst]
  · intro h
    have b := h.2 0
    rw [lossyArc_wconst, lossyArc_wconst] at b
    rcases b with hlt | ⟨hbot, _⟩
    · exact lt_irrefl _ hlt
    · exact WithBot.coe_ne_bot hbot

/-- The weak rule. -/
abbrev lossyWeak : List (List ℕ × List ℕ) := [([2, 1], [2, 0])]

/-- Both rules. -/
abbrev lossyPair := (([0], [1]) : List ℕ × List ℕ) :: lossyWeak

/-- The weak rule terminates. -/
theorem lossyWeak_terminates : StrTerminates lossyWeak := by
  refine Subrelation.wf (r := InvImage (· < ·) (fun w : List ℕ => w.count 1)) ?_ (InvImage.wf _ wellFounded_lt)
  intro v u step
  obtain ⟨x, y, r, hr, rfl, rfl⟩ := step
  have he : r = ([2, 1], [2, 0]) := List.mem_singleton.mp hr
  subst r
  change (x ++ ([2, 0] ++ y)).count 1 < (x ++ ([2, 1] ++ y)).count 1
  simp [List.count_append]

/-- The two rules together do not terminate. So a strict comparison of the two sides does not remove a rule for
steps at all positions. -/
theorem lossyPair_not_terminates : ¬ StrTerminates lossyPair := by
  have ab : StrStep lossyPair [2, 0] [2, 1] := ⟨[2], [], ([0], [1]), by decide, rfl, rfl⟩
  have ba : StrStep lossyPair [2, 1] [2, 0] := ⟨[], [], ([2, 1], [2, 0]), by decide, rfl, rfl⟩
  have no : ∀ w : List ℕ, Acc (fun x y => StrStep lossyPair y x) w → w = [2, 0] ∨ w = [2, 1] → False := by
    intro w h
    induction h with
    | intro y _ ih =>
      rintro (rfl|rfl)
      · exact ih [2, 1] ab (Or.inr rfl)
      · exact ih [2, 0] ba (Or.inl rfl)
  intro ht
  exact no [2, 0] (ht.apply _) (Or.inl rfl)

end Lossy

end ObservationBoundary.Meta.MatrixTermination
