/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.RunRanks
import ObservationBoundary.Meta.MatrixTermination.RunStringsReduction

set_option autoImplicit false

/-!
# A system in which each token makes one pass over the fuel

A head goes over a block of fuel and leaves two copies of each letter. It pays with one letter, turns around and changes
the copies into fuel on its way back. Then it becomes the second word of the input rule. If the weak rules convert this
word to the first word, then the first word becomes the head again, and the block has twice the length. Without this
conversion each head makes one pass only. A move of the fuel over a letter costs half of the fuel. The system terminates
for every input rule.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

/-! ## The system -/

/-- The rules without the input. The letter `B` is the fuel, the letter `B + 1` is a copy, the letter `B + 2` is the
head on the way forward, the letter `B + 3` is the head on the way back, and each letter `B + 4` pays for one pass. The
fuel does not go over the start letter `2`, and two letters of fuel go over another letter as one letter of fuel. -/
def passBase (rs : List (List ℕ × List ℕ)) (Γ : List ℕ) (B : ℕ) : List (List ℕ × List ℕ) :=
  (rs.map fun τ => (τ.1 ++ [B], τ.2)) ++ (((Γ.filter (· ≠ 2)).map fun x => ([x, B, B], [B, x])) ++
    [([B + 2, B], [B + 1, B + 1, B + 2]), ([B + 2, B + 4], [B + 3]), ([B + 1, B + 3], [B + 3, B])])

/-- Two rules for the input `ρ` in front of a fixed system. -/
def withPass (R₀ : List (List ℕ × List ℕ)) (B : ℕ) (ρ : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  ([B + 3], ρ.2) :: (ρ.1, [B + 2]) :: R₀

/-- The system of the input `ρ`. -/
def passSys (rs : List (List ℕ × List ℕ)) (Γ : List ℕ) (B : ℕ) (ρ : List ℕ × List ℕ) :
    List (List ℕ × List ℕ) := withPass (passBase rs Γ B) B ρ

/-- The rules of the system. -/
inductive PassRule (rs : List (List ℕ × List ℕ)) (Γ : List ℕ) (B : ℕ) (ρ : List ℕ × List ℕ) :
    List ℕ × List ℕ → Prop
  | enter : PassRule rs Γ B ρ ([B + 3], ρ.2)
  | leave : PassRule rs Γ B ρ (ρ.1, [B + 2])
  | use {τ : List ℕ × List ℕ} (h : τ ∈ rs) : PassRule rs Γ B ρ (τ.1 ++ [B], τ.2)
  | move {x : ℕ} (h : x ∈ Γ) (hx : x ≠ 2) : PassRule rs Γ B ρ ([x, B, B], [B, x])
  | copy : PassRule rs Γ B ρ ([B + 2, B], [B + 1, B + 1, B + 2])
  | turn : PassRule rs Γ B ρ ([B + 2, B + 4], [B + 3])
  | back : PassRule rs Γ B ρ ([B + 1, B + 3], [B + 3, B])

variable {rs : List (List ℕ × List ℕ)} {Γ : List ℕ} {B : ℕ} {ρ : List ℕ × List ℕ}

theorem mem_passSys {τ : List ℕ × List ℕ} : τ ∈ passSys rs Γ B ρ ↔ PassRule rs Γ B ρ τ := by
  constructor
  · intro h
    rcases List.mem_cons.1 h with rfl | h
    · exact .enter
    rcases List.mem_cons.1 h with rfl | h
    · exact .leave
    rcases List.mem_append.1 h with h | h
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 h
      exact .use hσ
    rcases List.mem_append.1 h with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
      exact .move h1 (by simpa using h2)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact .copy
      · exact .turn
      · exact .back
  · intro h
    cases h with
    | enter => exact List.mem_cons_self
    | leave => exact List.mem_cons_of_mem _ List.mem_cons_self
    | use h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.2 ⟨_, h, rfl⟩)))
    | move h hx => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h, by simpa using hx⟩, rfl⟩))))
    | copy => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_right _ (by simp))))
    | turn => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_right _ (by simp))))
    | back => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_right _ (by simp))))

theorem withPass_primrec (R₀ : List (List ℕ × List ℕ)) (B : ℕ) : Primrec (withPass R₀ B) :=
  Primrec.list_cons.comp (Primrec.pair (Primrec.const _) Primrec.snd)
    (Primrec.list_cons.comp (Primrec.pair Primrec.fst (Primrec.const _)) (Primrec.const _))

/-! ## Termination -/

section Terminates

/-- A scan from right to left with three numbers. The first number counts the letters `B + 4`, the heads on the way back
and the start letters. The second number counts the fuel up to the next head, copy or start letter. The third number
bounds the steps without a new head. -/
def pscan (B x : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if x = B then (s.1, s.2.1 + 1, s.2.2 + 1)
  else if x = B + 1 then (s.1, 0, s.2.2 + 2)
  else if x = B + 2 then (s.1, 0, s.2.2 + 4 * s.2.1)
  else if x = B + 3 then (s.1 + 2, 0, s.2.2)
  else if x = B + 4 then (s.1 + 3, s.2.1, s.2.2)
  else if x = 2 then (s.1 + 1, 0, s.2.2)
  else s

theorem pscan_fuel (C N W : ℕ) : pscan B B (C, N, W) = (C, N + 1, W + 1) := if_pos rfl

theorem pscan_copy (C N W : ℕ) : pscan B (B + 1) (C, N, W) = (C, 0, W + 2) := by
  unfold pscan
  rw [if_neg (by omega), if_pos rfl]

theorem pscan_forward (C N W : ℕ) : pscan B (B + 2) (C, N, W) = (C, 0, W + 4 * N) := by
  unfold pscan
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem pscan_backward (C N W : ℕ) : pscan B (B + 3) (C, N, W) = (C + 2, 0, W) := by
  unfold pscan
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem pscan_pay (C N W : ℕ) : pscan B (B + 4) (C, N, W) = (C + 3, N, W) := by
  unfold pscan
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem pscan_start (h : 2 < B) (C N W : ℕ) : pscan B 2 (C, N, W) = (C + 1, 0, W) := by
  unfold pscan
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem pscan_lt {x : ℕ} (h : x < B) (h2 : x ≠ 2) (s : ℕ × ℕ × ℕ) : pscan B x s = s := by
  unfold pscan
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h2]

theorem pscan_word {w : List ℕ} (h : ∀ x ∈ w, x < B) (h2 : ∀ x ∈ w, x ≠ 2) (s : ℕ × ℕ × ℕ) :
    w.foldr (pscan B) s = s := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.foldr_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) fun y hy => h2 y (List.mem_cons_of_mem _ hy),
      pscan_lt (h x List.mem_cons_self) (h2 x List.mem_cons_self)]

theorem pscan_started {w : List ℕ} (h : ∀ x ∈ w, x < B) (hs : Started w) (C N W : ℕ) :
    w.foldr (pscan B) (C, N, W) = (C + 1, 0, W) := by
  obtain ⟨v, rfl, hv⟩ := hs
  rw [List.foldr_cons, pscan_word (fun x hx => h x (List.mem_cons_of_mem _ hx)) hv,
    pscan_start (h 2 List.mem_cons_self)]

/-- The first number decreases, or it stays, the second number does not increase and the last number decreases. -/
def PLt (s t : ℕ × ℕ × ℕ) : Prop := s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2.1 ≤ t.2.1 ∧ s.2.2 < t.2.2)

theorem pscan_mono {s t : ℕ × ℕ × ℕ} (h : PLt s t) (x : ℕ) : PLt (pscan B x s) (pscan B x t) := by
  obtain ⟨C, N, W⟩ := s
  obtain ⟨C', N', W'⟩ := t
  rcases h with h | ⟨h1, h2, h3⟩
  · dsimp only at h
    unfold pscan
    split_ifs <;> (left; dsimp only; omega)
  · dsimp only at h1 h2 h3
    unfold pscan
    split_ifs <;> (right; dsimp only; omega)

theorem pscan_foldr {s t : ℕ × ℕ × ℕ} (h : PLt s t) (x : List ℕ) :
    PLt (x.foldr (pscan B) s) (x.foldr (pscan B) t) := by
  induction x with
  | nil => exact h
  | cons b x ih => exact pscan_mono ih b

theorem passRule_scan (hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x < B) (hsh : ∀ τ ∈ rs, Shape τ)
    (hΓ : ∀ x ∈ Γ, x < B) (hρ : ∀ x ∈ ρ.1 ++ ρ.2, x < B) (hs : Started ρ.1 ∧ Started ρ.2) {τ : List ℕ × List ℕ}
    (h : PassRule rs Γ B ρ τ) (s : ℕ × ℕ × ℕ) : PLt (τ.2.foldr (pscan B) s) (τ.1.foldr (pscan B) s) := by
  obtain ⟨C, N, W⟩ := s
  cases h with
  | enter =>
    dsimp only
    rw [pscan_started (fun x hx => hρ x (List.mem_append_right _ hx)) hs.2, List.foldr_cons, List.foldr_nil,
      pscan_backward]
    exact Or.inl (by dsimp only; omega)
  | leave =>
    dsimp only
    rw [pscan_started (fun x hx => hρ x (List.mem_append_left _ hx)) hs.1, List.foldr_cons, List.foldr_nil,
      pscan_forward]
    exact Or.inl (by dsimp only; omega)
  | @use τ h =>
    dsimp only
    have r1 : ∀ x ∈ τ.1, x < B := fun x hx => hrs τ h x (List.mem_append_left _ hx)
    have r2 : ∀ x ∈ τ.2, x < B := fun x hx => hrs τ h x (List.mem_append_right _ hx)
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, pscan_fuel]
    rcases hsh τ h with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [pscan_word r1 h2, pscan_word r2 h3]
      exact Or.inr ⟨rfl, Nat.le_succ N, Nat.lt_succ_self W⟩
    · rw [pscan_started r1 h2, pscan_started r2 h3]
      exact Or.inr ⟨rfl, le_rfl, Nat.lt_succ_self W⟩
  | @move x h hx =>
    dsimp only
    rw [List.foldr_cons, List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons, List.foldr_cons,
      List.foldr_nil, pscan_fuel, pscan_fuel, pscan_lt (hΓ x h) hx, pscan_lt (hΓ x h) hx, pscan_fuel]
    exact Or.inr ⟨rfl, Nat.le_succ _, Nat.lt_succ_self _⟩
  | copy =>
    dsimp only
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons,
      List.foldr_nil, pscan_fuel, pscan_forward, pscan_copy, pscan_copy, pscan_forward]
    refine Or.inr ⟨rfl, le_rfl, ?_⟩
    dsimp only
    omega
  | turn =>
    dsimp only
    rw [List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons, List.foldr_nil, pscan_backward, pscan_pay,
      pscan_forward]
    exact Or.inl (by dsimp only; omega)
  | back =>
    dsimp only
    rw [List.foldr_cons, List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons, List.foldr_nil,
      pscan_fuel, pscan_backward, pscan_backward, pscan_copy]
    exact Or.inr ⟨rfl, le_rfl, Nat.lt_succ_self _⟩

/-- Termination. The system terminates for every rule `ρ` with two sides that begin with the start letter. -/
theorem passSys_terminates (hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x < B) (hsh : ∀ τ ∈ rs, Shape τ)
    (hΓ : ∀ x ∈ Γ, x < B) (hρ : ∀ x ∈ ρ.1 ++ ρ.2, x < B) (hs : Started ρ.1 ∧ Started ρ.2) :
    StrTerminates (passSys rs Γ B ρ) := by
  let g : List ℕ → ℕ × ℕ × ℕ := fun w => w.foldr (pscan B) (0, 0, 0)
  let m : List ℕ → ℕ × ℕ := fun w => ((g w).1, (g w).2.2)
  have hwf : WellFounded (Prod.Lex (α := ℕ) (β := ℕ) (· < ·) (· < ·)) :=
    (Prod.lex ⟨(· < ·), wellFounded_lt⟩ ⟨(· < ·), wellFounded_lt⟩).wf
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) m) ?_ (InvImage.wf m hwf)
  rintro v u ⟨x, y, τ, hτ, rfl, rfl⟩
  have h1 : PLt (g (x ++ (τ.2 ++ y))) (g (x ++ (τ.1 ++ y))) := by
    show PLt ((x ++ (τ.2 ++ y)).foldr (pscan B) _) ((x ++ (τ.1 ++ y)).foldr (pscan B) _)
    rw [List.foldr_append, List.foldr_append, List.foldr_append, List.foldr_append]
    exact pscan_foldr (passRule_scan hrs hsh hΓ hρ hs (mem_passSys.1 hτ) _) x
  refine Prod.lex_def.2 ?_
  rcases h1 with h2 | ⟨h2, _, h3⟩
  · exact Or.inl h2
  · exact Or.inr ⟨h2, h3⟩

end Terminates

/-! ## The passes -/

/-- A block of fuel goes over one letter and loses half of its length. -/
theorem pass_letter {x : ℕ} (hx : x ∈ Γ) (h2 : x ≠ 2) (n : ℕ) :
    StrSteps (passSys rs Γ B ρ) (x :: List.replicate (2 * n) B) (List.replicate n B ++ [x]) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have h3 : StrSteps (passSys rs Γ B ρ) ([x, B, B] ++ List.replicate (2 * n) B)
        ([B, x] ++ List.replicate (2 * n) B) := StrSteps.rule (mem_passSys.2 (.move hx h2)) _
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    exact h3.trans (StrSteps.front ih [B])

/-- A block of fuel goes over a word over `Γ` without the start letter. -/
theorem pass_move {y : List ℕ} (hy : ∀ x ∈ y, x ∈ Γ) (h2 : ∀ x ∈ y, x ≠ 2) (n : ℕ) :
    StrSteps (passSys rs Γ B ρ) (y ++ List.replicate (2 ^ y.length * n) B) (List.replicate n B ++ y) := by
  induction y generalizing n with
  | nil =>
    rw [List.length_nil, pow_zero, one_mul, List.append_nil]
    exact .refl
  | cons x y ih =>
    have h1 := StrSteps.front (ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
      (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) (2 * n)) [x]
    have h3 := StrSteps.back (pass_letter (rs := rs) (B := B) (ρ := ρ) (hy x List.mem_cons_self)
      (h2 x List.mem_cons_self) n) y
    rw [List.append_assoc] at h3
    rw [List.length_cons, pow_succ, mul_assoc]
    exact h1.trans h3

/-- An exchange in a word that begins with the start letter. The part behind the place of the exchange has no start
letter, and the new word begins with the start letter. -/
theorem started_exchange {x y : List ℕ} {τ : List ℕ × List ℕ} (hne : τ.1 ≠ []) (hsh : Shape τ)
    (h : Started (x ++ (τ.1 ++ y))) : (∀ z ∈ y, z ≠ 2) ∧ Started (x ++ (τ.2 ++ y)) := by
  obtain ⟨t, ht, h2⟩ := h
  cases x with
  | nil =>
    rcases hsh with ⟨h3, _⟩ | ⟨⟨v, hv, _⟩, ⟨v', hv', h4⟩⟩
    · exfalso
      cases h5 : τ.1 with
      | nil => exact hne h5
      | cons c r =>
        rw [h5] at ht
        have h6 : c = 2 := (List.cons.inj ht).1
        exact h3 c (by rw [h5]; exact List.mem_cons_self) h6
    · rw [hv] at ht
      have h5 : v ++ y = t := (List.cons.inj ht).2
      have h6 : ∀ z ∈ y, z ≠ 2 := fun z hz => h2 z (by rw [← h5]; exact List.mem_append_right _ hz)
      refine ⟨h6, v' ++ y, by rw [hv']; rfl, fun z hz => ?_⟩
      rcases List.mem_append.1 hz with hz | hz
      · exact h4 z hz
      · exact h6 z hz
  | cons c x =>
    have h3 : c = 2 := (List.cons.inj ht).1
    have h4 : x ++ (τ.1 ++ y) = t := (List.cons.inj ht).2
    have h5 : ∀ z ∈ τ.1, z ≠ 2 := fun z hz =>
      h2 z (by rw [← h4]; exact List.mem_append_right _ (List.mem_append_left _ hz))
    have h6 : ∀ z ∈ y, z ≠ 2 := fun z hz =>
      h2 z (by rw [← h4]; exact List.mem_append_right _ (List.mem_append_right _ hz))
    refine ⟨h6, x ++ (τ.2 ++ y), by rw [h3]; rfl, fun z hz => ?_⟩
    rcases hsh with ⟨_, h7⟩ | ⟨⟨v, hv, _⟩, _⟩
    · rcases List.mem_append.1 hz with hz | hz
      · exact h2 z (by rw [← h4]; exact List.mem_append_left _ hz)
      rcases List.mem_append.1 hz with hz | hz
      · exact h7 z hz
      · exact h6 z hz
    · exact absurd rfl (h5 2 (by rw [hv]; exact List.mem_cons_self))

/-- A sequence of exchanges in a word that begins with the start letter uses a fixed number of letters of fuel. -/
theorem pass_steps (hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x ∈ Γ) (hne : ∀ τ ∈ rs, τ.1 ≠ []) (hsh : ∀ τ ∈ rs, Shape τ)
    {u v : List ℕ} (h : StrSteps rs u v) (hu : ∀ x ∈ u, x ∈ Γ) (hs : Started u) :
    ∃ N, (∀ n, StrSteps (passSys rs Γ B ρ) (u ++ List.replicate (n + N) B) (v ++ List.replicate n B)) ∧
      (∀ x ∈ v, x ∈ Γ) ∧ Started v := by
  induction h with
  | refl => exact ⟨0, fun n => .refl, hu, hs⟩
  | tail _ h ih =>
    obtain ⟨N, h1, h2, h3⟩ := ih
    obtain ⟨x, y, τ, hτ, rfl, rfl⟩ := h
    obtain ⟨h4, h5⟩ := started_exchange (hne τ hτ) (hsh τ hτ) h3
    have hy : ∀ z ∈ y, z ∈ Γ := fun z hz => h2 z (List.mem_append_right _ (List.mem_append_right _ hz))
    have h6 : StrSteps (passSys rs Γ B ρ) (x ++ (τ.1 ++ y) ++ List.replicate (2 ^ y.length) B)
        (x ++ (τ.2 ++ y)) := by
      have a1 := StrSteps.front (StrSteps.front (pass_move (rs := rs) (B := B) (ρ := ρ) hy h4 1) τ.1) x
      have a2 := StrSteps.front (StrSteps.rule (mem_passSys.2 (PassRule.use (Γ := Γ) (B := B) (ρ := ρ) hτ)) y) x
      dsimp only at a2
      rw [List.append_assoc τ.1] at a2
      rw [mul_one] at a1
      have e : x ++ (τ.1 ++ y) ++ List.replicate (2 ^ y.length) B =
          x ++ (τ.1 ++ (y ++ List.replicate (2 ^ y.length) B)) := by simp only [List.append_assoc]
      rw [e]
      exact a1.trans a2
    refine ⟨N + 2 ^ y.length, fun n => ?_, fun z hz => ?_, h5⟩
    · have a1 := h1 (n + 2 ^ y.length)
      have a2 := StrSteps.back h6 (List.replicate n B)
      rw [List.append_assoc, ← List.replicate_add, Nat.add_comm (2 ^ y.length) n] at a2
      rw [show n + (N + 2 ^ y.length) = n + 2 ^ y.length + N by omega]
      exact a1.trans a2
    · rcases List.mem_append.1 hz with h | h
      · exact h2 z (List.mem_append_left _ h)
      rcases List.mem_append.1 h with h | h
      · exact hrs τ hτ z (List.mem_append_right _ h)
      · exact hy z h

/-- The head on the way forward leaves two copies of each letter of fuel. -/
theorem pass_copy (n : ℕ) : StrSteps (passSys rs Γ B ρ) ((B + 2) :: List.replicate n B)
    (List.replicate (2 * n) (B + 1) ++ [B + 2]) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have h1 := StrSteps.rule (mem_passSys.2 (PassRule.copy (rs := rs) (Γ := Γ) (B := B) (ρ := ρ)))
      (List.replicate n B)
    have h2 := StrSteps.front ih [B + 1, B + 1]
    have e : List.replicate (2 * (n + 1)) (B + 1) ++ [B + 2] =
        [B + 1, B + 1] ++ (List.replicate (2 * n) (B + 1) ++ [B + 2]) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
      rfl
    rw [e]
    exact h1.trans h2

/-- The head on the way back changes the copies into fuel. -/
theorem pass_back (n : ℕ) : StrSteps (passSys rs Γ B ρ) (List.replicate n (B + 1) ++ [B + 3])
    ((B + 3) :: List.replicate n B) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have h1 := StrSteps.front ih [B + 1]
    have h2 := StrSteps.rule (mem_passSys.2 (PassRule.back (rs := rs) (Γ := Γ) (B := B) (ρ := ρ)))
      (List.replicate n B)
    exact h1.trans h2

/-- One pass doubles the part of the fuel above `N` if the second word becomes the first word with `N` letters of
fuel. -/
theorem pass_round {N : ℕ} (hN : ∀ n, StrSteps (passSys rs Γ B ρ) (ρ.2 ++ List.replicate (n + N) B)
    (ρ.1 ++ List.replicate n B)) (j : ℕ) (t : List ℕ) :
    StrSteps (passSys rs Γ B ρ) ((B + 2) :: (List.replicate (N + j) B ++ ((B + 4) :: t)))
      ((B + 2) :: (List.replicate (N + 2 * j) B ++ t)) := by
  have a1 := StrSteps.back (pass_copy (rs := rs) (Γ := Γ) (B := B) (ρ := ρ) (N + j)) ((B + 4) :: t)
  have a2 := StrSteps.front (StrSteps.rule (mem_passSys.2 (PassRule.turn (rs := rs) (Γ := Γ) (B := B) (ρ := ρ))) t)
    (List.replicate (2 * (N + j)) (B + 1))
  have a3 := StrSteps.back (pass_back (rs := rs) (Γ := Γ) (B := B) (ρ := ρ) (2 * (N + j))) t
  have a4 := StrSteps.rule (mem_passSys.2 (PassRule.enter (rs := rs) (Γ := Γ) (B := B) (ρ := ρ)))
    (List.replicate (2 * (N + j)) B ++ t)
  have a5 := StrSteps.back (hN (N + 2 * j)) t
  have a6 := StrSteps.rule (mem_passSys.2 (PassRule.leave (rs := rs) (Γ := Γ) (B := B) (ρ := ρ)))
    (List.replicate (N + 2 * j) B ++ t)
  dsimp only at a2 a4 a6
  rw [List.append_assoc] at a1 a3
  rw [List.append_assoc, List.append_assoc, show N + 2 * j + N = 2 * (N + j) by ring] at a5
  exact ((((a1.trans a2).trans a3).trans a4).trans a5).trans a6

/-- `k` letters `B + 4` pay for `k` passes. -/
theorem pass_rounds {N : ℕ} (hN : ∀ n, StrSteps (passSys rs Γ B ρ) (ρ.2 ++ List.replicate (n + N) B)
    (ρ.1 ++ List.replicate n B)) (k j : ℕ) :
    StrSteps (passSys rs Γ B ρ) ((B + 2) :: (List.replicate (N + j) B ++ List.replicate k (B + 4)))
      ((B + 2) :: List.replicate (N + 2 ^ k * j) B) := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, one_mul, List.replicate_zero, List.append_nil]
  | succ k ih =>
    have h1 := pass_round hN j (List.replicate k (B + 4))
    have h2 := ih (2 * j)
    rw [pow_succ, mul_assoc]
    exact h1.trans h2

/-- For each `m` a word of length `m + c` over a finite list of letters reaches a word of length at least `2 ^ m`. -/
def Doubles (R : List (List ℕ × List ℕ)) : Prop :=
  ∃ (Δ : List ℕ) (c : ℕ), ∀ m, ∃ u v, (∀ x ∈ u, x ∈ Δ) ∧ u.length = m + c ∧ 2 ^ m ≤ v.length ∧ StrSteps R u v

/-- The growth. If the two sides of `ρ` are convertible, then the lengths grow exponentially. -/
theorem doubles_of_conv (hs : ∀ τ ∈ rs, τ.swap ∈ rs) (hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x ∈ Γ)
    (hne : ∀ τ ∈ rs, τ.1 ≠ []) (hsh : ∀ τ ∈ rs, Shape τ) (hρ : ∀ x ∈ ρ.1 ++ ρ.2, x ∈ Γ) (h2 : Started ρ.2)
    (h : StrConv rs ρ.1 ρ.2) : Doubles (passSys rs Γ B ρ) := by
  obtain ⟨N, hN, _⟩ := pass_steps (B := B) (ρ := ρ) hrs hne hsh (StrConv.steps hs h.symm)
    (fun x hx => hρ x (List.mem_append_right _ hx)) h2
  refine ⟨[B, B + 2, B + 4], N + 2, fun m => ⟨_, _, fun x hx => ?_, ?_, ?_, pass_rounds hN m 1⟩⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · simp
    rcases List.mem_append.1 hx with hx | hx
    · rw [List.eq_of_mem_replicate hx]
      simp
    · rw [List.eq_of_mem_replicate hx]
      simp
  · rw [List.length_cons, List.length_append, List.length_replicate, List.length_replicate]
    omega
  · rw [List.length_cons, List.length_replicate]
    omega

end ObservationBoundary.Meta.MatrixTermination
