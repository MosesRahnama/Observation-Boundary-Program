/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.RunRemoval

set_option autoImplicit false

/-!
# Terminating string rewriting systems and matrix interpretations

`RunRemoval.lean` gives one finite system `rs` of exchanges and rules `ρ` such that no algorithm separates the rules
with a finite system of cells from the rules with convertible sides. Here each `ρ` gives a string rewriting system
that terminates for every `ρ`. Each exchange needs a letter of fuel. If the sides of `ρ` are convertible, then a loop
doubles the fuel, and a second letter doubles the number of the loops. So a word of length `m` reaches words of a length
of at least `2 ^ 2 ^ m`, and no matrix interpretation orients all rules. If a finite system of cells separates `ρ`,
then a monotone matrix interpretation over the natural numbers orients all rules.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## The system -/

/-- The rules without the input. The letter `B` is the fuel, the letter `B + 1` doubles the fuel, the letter `B + 2`
doubles the letters `B + 3`, and each letter `B + 3` pays for one loop. -/
def fuelBase (rs : List (List ℕ × List ℕ)) (Γ : List ℕ) (B : ℕ) : List (List ℕ × List ℕ) :=
  (rs.map fun τ => (τ.1 ++ [B], τ.2)) ++ ((Γ.map fun x => ([x, B], [B, x])) ++
    [([B + 1, B], [B, B, B + 1]), ([B + 3, B + 2], [B + 2, B + 3, B + 3]), ([B + 2], [])])

/-- Two rules for the input `ρ` in front of a fixed system. -/
def withRule (R₀ : List (List ℕ × List ℕ)) (B : ℕ) (ρ : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  ((B + 3) :: ρ.1, ρ.2 ++ [B + 1]) :: (ρ.1 ++ [B], ρ.1) :: R₀

/-- The system of the input `ρ`. -/
def fuelSys (rs : List (List ℕ × List ℕ)) (Γ : List ℕ) (B : ℕ) (ρ : List ℕ × List ℕ) :
    List (List ℕ × List ℕ) := withRule (fuelBase rs Γ B) B ρ

/-- The rules of the system. -/
inductive FuelRule (rs : List (List ℕ × List ℕ)) (Γ : List ℕ) (B : ℕ) (ρ : List ℕ × List ℕ) :
    List ℕ × List ℕ → Prop
  | loop : FuelRule rs Γ B ρ ((B + 3) :: ρ.1, ρ.2 ++ [B + 1])
  | burn : FuelRule rs Γ B ρ (ρ.1 ++ [B], ρ.1)
  | use {τ : List ℕ × List ℕ} (h : τ ∈ rs) : FuelRule rs Γ B ρ (τ.1 ++ [B], τ.2)
  | move {x : ℕ} (h : x ∈ Γ) : FuelRule rs Γ B ρ ([x, B], [B, x])
  | double : FuelRule rs Γ B ρ ([B + 1, B], [B, B, B + 1])
  | copy : FuelRule rs Γ B ρ ([B + 3, B + 2], [B + 2, B + 3, B + 3])
  | drop : FuelRule rs Γ B ρ ([B + 2], [])

variable {rs : List (List ℕ × List ℕ)} {Γ : List ℕ} {B : ℕ} {ρ : List ℕ × List ℕ}

theorem mem_fuelSys {τ : List ℕ × List ℕ} : τ ∈ fuelSys rs Γ B ρ ↔ FuelRule rs Γ B ρ τ := by
  constructor
  · intro h
    rcases List.mem_cons.1 h with rfl | h
    · exact .loop
    rcases List.mem_cons.1 h with rfl | h
    · exact .burn
    rcases List.mem_append.1 h with h | h
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 h
      exact .use hσ
    rcases List.mem_append.1 h with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact .move hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact .double
      · exact .copy
      · exact .drop
  · intro h
    cases h with
    | loop => exact List.mem_cons_self
    | burn => exact List.mem_cons_of_mem _ List.mem_cons_self
    | use h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.2 ⟨_, h, rfl⟩)))
    | move h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map.2 ⟨_, h, rfl⟩))))
    | double => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_right _ (by simp))))
    | copy => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_right _ (by simp))))
    | drop => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_right _ (by simp))))

theorem withRule_primrec (R₀ : List (List ℕ × List ℕ)) (B : ℕ) : Primrec (withRule R₀ B) :=
  Primrec.list_cons.comp
    (Primrec.pair (Primrec.list_cons.comp (Primrec.const _) Primrec.fst)
      (Primrec.list_append.comp Primrec.snd (Primrec.const _)))
    (Primrec.list_cons.comp (Primrec.pair (Primrec.list_append.comp Primrec.fst (Primrec.const _)) Primrec.fst)
      (Primrec.const _))

theorem exists_length_bound (rs : List (List ℕ × List ℕ)) : ∃ a : ℕ, ∀ τ ∈ rs, τ.2.length + 1 ≤ a := by
  induction rs with
  | nil => exact ⟨0, fun τ h => absurd h List.not_mem_nil⟩
  | cons τ rs ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a + (τ.2.length + 1), fun σ hσ => ?_⟩
    rcases List.mem_cons.1 hσ with rfl | hσ
    · omega
    · have := ha σ hσ
      omega

theorem exists_letter_bound (Γ : List ℕ) : ∃ B : ℕ, ∀ x ∈ Γ, x < B := by
  induction Γ with
  | nil => exact ⟨0, fun x h => absurd h List.not_mem_nil⟩
  | cons y Γ ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B + y + 1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := hB x hx
      omega

/-! ## Termination -/

section Terminates

variable {a : ℕ}

/-- A scan from right to left with four numbers. The first two numbers bound the letters `B + 3`, and the last two
numbers bound the other steps. -/
def fscan (B a x : ℕ) (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if x = B + 2 then (3 * s.1 + 1, s.2.1, s.2.2.1, s.2.2.2 + 1)
  else if x = B + 3 then (s.1, s.2.1 + s.1, s.2.2.1, s.2.2.2)
  else if x = B then (s.1, s.2.1, s.2.2.1 + 1, s.2.2.2 + a * s.2.2.1 + 1)
  else if x = B + 1 then (s.1, s.2.1, 2 * s.2.2.1, 4 * s.2.2.2 + a * s.2.2.1)
  else (s.1, s.2.1, s.2.2.1, s.2.2.2 + s.2.2.1)

theorem fscan_e (P V n W : ℕ) : fscan B a (B + 2) (P, V, n, W) = (3 * P + 1, V, n, W + 1) := if_pos rfl

theorem fscan_k (P V n W : ℕ) : fscan B a (B + 3) (P, V, n, W) = (P, V + P, n, W) := by
  unfold fscan
  rw [if_neg (by omega), if_pos rfl]

theorem fscan_f (P V n W : ℕ) : fscan B a B (P, V, n, W) = (P, V, n + 1, W + a * n + 1) := by
  unfold fscan
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fscan_d (P V n W : ℕ) : fscan B a (B + 1) (P, V, n, W) = (P, V, 2 * n, 4 * W + a * n) := by
  unfold fscan
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem fscan_lt {x : ℕ} (h : x < B) (P V n W : ℕ) : fscan B a x (P, V, n, W) = (P, V, n, W + n) := by
  unfold fscan
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem fscan_word {w : List ℕ} (h : ∀ x ∈ w, x < B) (P V n W : ℕ) :
    w.foldr (fscan B a) (P, V, n, W) = (P, V, n, W + w.length * n) := by
  induction w with
  | nil => rw [List.foldr_nil, List.length_nil, Nat.zero_mul, Nat.add_zero]
  | cons x w ih =>
    rw [List.foldr_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy), fscan_lt (h x List.mem_cons_self),
      List.length_cons, Nat.succ_mul, Nat.add_assoc]

/-- The first number does not increase, and the pair of the second and the fourth number decreases. -/
def FLt (s t : ℕ × ℕ × ℕ × ℕ) : Prop :=
  s.1 ≤ t.1 ∧ (s.2.1 < t.2.1 ∨ (s.2.1 = t.2.1 ∧ s.2.2.1 ≤ t.2.2.1 ∧ s.2.2.2 < t.2.2.2))

theorem fscan_mono {s t : ℕ × ℕ × ℕ × ℕ} (h : FLt s t) (x : ℕ) : FLt (fscan B a x s) (fscan B a x t) := by
  obtain ⟨P, V, n, W⟩ := s
  obtain ⟨P', V', n', W'⟩ := t
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  rcases h2 with h2 | ⟨h2, h3, h4⟩
  · unfold fscan
    split_ifs <;> (unfold FLt; dsimp only; omega)
  · have h5 := Nat.mul_le_mul_left a h3
    unfold fscan
    split_ifs <;> (unfold FLt; dsimp only; omega)

theorem fscan_foldr {s t : ℕ × ℕ × ℕ × ℕ} (h : FLt s t) (x : List ℕ) :
    FLt (x.foldr (fscan B a) s) (x.foldr (fscan B a) t) := by
  induction x with
  | nil => exact h
  | cons b x ih => exact fscan_mono ih b

theorem one_le_fscan (w : List ℕ) {s : ℕ × ℕ × ℕ × ℕ} (h : 1 ≤ s.1) :
    1 ≤ (w.foldr (fscan B a) s).1 := by
  induction w with
  | nil => exact h
  | cons x w ih =>
    rw [List.foldr_cons]
    generalize w.foldr (fscan B a) s = t at ih
    unfold fscan
    split_ifs <;> (dsimp only; omega)

theorem fuelRule_scan (hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x < B) (ha : ∀ τ ∈ rs, τ.2.length + 1 ≤ a)
    (hΓ : ∀ x ∈ Γ, x < B) (hρ : ∀ x ∈ ρ.1 ++ ρ.2, x < B) {τ : List ℕ × List ℕ} (h : FuelRule rs Γ B ρ τ)
    {s : ℕ × ℕ × ℕ × ℕ} (hs : 1 ≤ s.1) :
    FLt (τ.2.foldr (fscan B a) s) (τ.1.foldr (fscan B a) s) := by
  obtain ⟨P, V, n, W⟩ := s
  dsimp only at hs
  have r1 : ∀ x ∈ ρ.1, x < B := fun x hx => hρ x (List.mem_append_left _ hx)
  have r2 : ∀ x ∈ ρ.2, x < B := fun x hx => hρ x (List.mem_append_right _ hx)
  cases h with
  | loop =>
    dsimp only
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, List.foldr_cons, fscan_d, fscan_word r1,
      fscan_word r2, fscan_k]
    exact ⟨le_rfl, Or.inl (by dsimp only; omega)⟩
  | burn =>
    dsimp only
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, fscan_f, fscan_word r1, fscan_word r1]
    have h1 : ρ.1.length * n ≤ ρ.1.length * (n + 1) := Nat.mul_le_mul_left _ (Nat.le_succ n)
    refine ⟨le_rfl, Or.inr ⟨rfl, Nat.le_succ n, ?_⟩⟩
    dsimp only
    omega
  | @use τ h =>
    dsimp only
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, fscan_f,
      fscan_word fun x hx => hrs τ h x (List.mem_append_left _ hx),
      fscan_word fun x hx => hrs τ h x (List.mem_append_right _ hx)]
    have h1 := Nat.mul_le_mul_right n ((Nat.le_succ _).trans (ha τ h))
    refine ⟨le_rfl, Or.inr ⟨rfl, Nat.le_succ n, ?_⟩⟩
    dsimp only
    omega
  | @move x h =>
    dsimp only
    rw [List.foldr_cons, List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons, List.foldr_nil,
      fscan_f, fscan_lt (hΓ x h), fscan_lt (hΓ x h), fscan_f]
    refine ⟨le_rfl, Or.inr ⟨rfl, le_rfl, ?_⟩⟩
    dsimp only
    omega
  | double =>
    dsimp only
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons,
      List.foldr_nil, fscan_f, fscan_d, fscan_d, fscan_f, fscan_f]
    refine ⟨le_rfl, Or.inr ⟨rfl, ?_, ?_⟩⟩
    · dsimp only
      omega
    · have h1 : a * (2 * n) = 2 * (a * n) := by ring
      have h2 : a * (2 * n + 1) = 2 * (a * n) + a := by ring
      have h3 : a * (n + 1) = a * n + a := by ring
      dsimp only
      omega
  | copy =>
    dsimp only
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons,
      List.foldr_nil, fscan_e, fscan_k, fscan_k, fscan_k, fscan_e]
    refine ⟨le_rfl, Or.inl ?_⟩
    dsimp only
    omega
  | drop =>
    dsimp only
    rw [List.foldr_cons, List.foldr_nil, fscan_e]
    refine ⟨?_, Or.inr ⟨rfl, le_rfl, ?_⟩⟩
    · dsimp only
      omega
    · dsimp only
      omega

/-- Termination. The system terminates for every rule `ρ`. -/
theorem fuelSys_terminates (hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x < B) (hΓ : ∀ x ∈ Γ, x < B)
    (hρ : ∀ x ∈ ρ.1 ++ ρ.2, x < B) : StrTerminates (fuelSys rs Γ B ρ) := by
  obtain ⟨a, ha⟩ := exists_length_bound rs
  let g : List ℕ → ℕ × ℕ × ℕ × ℕ := fun w => w.foldr (fscan B a) (1, 0, 0, 0)
  let m : List ℕ → ℕ × ℕ := fun w => ((g w).2.1, (g w).2.2.2)
  have hwf : WellFounded (Prod.Lex (α := ℕ) (β := ℕ) (· < ·) (· < ·)) :=
    (Prod.lex ⟨(· < ·), wellFounded_lt⟩ ⟨(· < ·), wellFounded_lt⟩).wf
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) m) ?_ (InvImage.wf m hwf)
  rintro v u ⟨x, y, τ, hτ, rfl, rfl⟩
  have h1 : FLt (g (x ++ (τ.2 ++ y))) (g (x ++ (τ.1 ++ y))) := by
    show FLt ((x ++ (τ.2 ++ y)).foldr (fscan B a) _) ((x ++ (τ.1 ++ y)).foldr (fscan B a) _)
    rw [List.foldr_append, List.foldr_append, List.foldr_append, List.foldr_append]
    exact fscan_foldr (fuelRule_scan hrs ha hΓ hρ (mem_fuelSys.1 hτ) (one_le_fscan y le_rfl)) x
  refine Prod.lex_def.2 ?_
  rcases h1.2 with h2 | ⟨h2, _, h3⟩
  · exact Or.inl h2
  · exact Or.inr ⟨h2, h3⟩

end Terminates

/-! ## Linear forms and interpretations -/

section Forms

variable {ι : Type} [Fintype ι]

/-- A linear function with natural coefficients. -/
def LinForm (g : (ι → ℕ) → ℕ) : Prop := ∃ (r : ι → ℕ) (c : ℕ), ∀ y, g y = ∑ j, r j * y j + c

theorem LinForm.coord [DecidableEq ι] (i : ι) : LinForm fun y : ι → ℕ => y i :=
  ⟨Pi.single i 1, 0, fun y => by
    rw [add_zero, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h⟩

theorem LinForm.const (c : ℕ) : LinForm fun _ : ι → ℕ => c :=
  ⟨0, c, fun y => by simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]⟩

theorem LinForm.add {g g' : (ι → ℕ) → ℕ} (h : LinForm g) (h' : LinForm g') :
    LinForm fun y => g y + g' y := by
  obtain ⟨r, c, h⟩ := h
  obtain ⟨r', c', h'⟩ := h'
  refine ⟨r + r', c + c', fun y => ?_⟩
  simp only [h, h', Pi.add_apply, add_mul, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

theorem LinForm.mul {g : (ι → ℕ) → ℕ} (m : ℕ) (h : LinForm g) : LinForm fun y => m * g y := by
  obtain ⟨r, c, h⟩ := h
  exact ⟨fun j => m * r j, m * c, fun y => by simp only [h, mul_add, Finset.mul_sum, mul_assoc]⟩

/-- Functions with linear forms as coordinates give a matrix interpretation. The coordinate `i₀` is the strict
coordinate. -/
theorem exists_interpretation_of_forms [DecidableEq ι] (i₀ : ι) {F : ℕ → (ι → ℕ) → ι → ℕ}
    (hF : ∀ a i, LinForm fun y => F a y i)
    (hm : ∀ a y, F a y i₀ + 1 ≤ F a (y + Pi.single i₀ 1) i₀) {R : List (List ℕ × List ℕ)}
    (h : ∀ τ ∈ R, ∀ y, (∀ i, τ.2.foldr F y i ≤ τ.1.foldr F y i) ∧
      τ.2.foldr F y i₀ + 1 ≤ τ.1.foldr F y i₀) :
    ∃ (D : ℕ) (I : Interpretation ℕ strSig (D + 1)), I.IsMonotone {0} ∧
      ∀ τ ∈ R, I.Orients {0} 1 (strT τ.1) (strT τ.2) := by
  choose r c hrc using hF
  let m : ℕ → Matrix ι ι ℕ := fun a => Matrix.of (r a)
  have hval : ∀ w y, evalF m c w y = w.foldr F y := by
    intro w y
    induction w with
    | nil => rfl
    | cons a w ih =>
      funext i
      show ∑ j, r a i j * evalF m c w y j + c a i = F a (w.foldr F y) i
      rw [ih]
      exact (hrc a i _).symm
  obtain ⟨D, e, he⟩ := exists_first i₀
  refine ⟨D, idxI m c e, fun s p i hi => ⟨0, rfl, ?_⟩, fun τ hτ α => ⟨fun i => ?_, 0, rfl, ?_⟩⟩
  · rw [Set.mem_singleton_iff.1 hi]
    show 1 ≤ r s (e 0) (e 0)
    rw [he]
    have h1 := hm s 0
    have h2 : F s 0 i₀ = c s i₀ := by
      refine (hrc s i₀ 0).trans ?_
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    have h3 : F s (0 + Pi.single i₀ 1) i₀ = r s i₀ i₀ + c s i₀ := by
      refine (hrc s i₀ (0 + Pi.single i₀ 1)).trans ?_
      rw [zero_add, Finset.sum_eq_single i₀]
      · rw [Pi.single_eq_same, mul_one]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    omega
  · rw [idxI_eval, idxI_eval, hval, hval]
    exact (h τ hτ _).1 _
  · rw [idxI_eval, idxI_eval, hval, hval, he]
    exact (h τ hτ _).2

end Forms

/-! ## The functions of the letters -/

/-- Three numbers. The first number counts one unit, the second number counts the fuel, and the third number is the
value. -/
abbrev Triple := ℕ × ℕ × ℕ

def triS (t : Triple) : Triple := (t.1, t.2.1, t.2.2 + t.2.1)

def triA (t s : Triple) : Triple := (t.1, t.2.1 + s.2.1, t.2.2 + s.2.2)

def triT (a : ℕ) (t : Triple) : Triple := (t.1, t.2.1, 3 * t.2.2 + (a + 1) * t.2.1 + t.1)

def triF (a : ℕ) (t : Triple) : Triple := (t.1, t.2.1 + t.1, t.2.2 + a * t.2.1 + t.1)

def triD (a : ℕ) (t : Triple) : Triple := (t.1, 2 * t.2.1, 4 * t.2.2 + a * t.2.1)

/-- The order of the triples. -/
def TLe (t t' : Triple) : Prop := t.1 ≤ t'.1 ∧ t.2.1 ≤ t'.2.1 ∧ t.2.2 ≤ t'.2.2

theorem TLe.refl (t : Triple) : TLe t t := ⟨le_rfl, le_rfl, le_rfl⟩

theorem triS_iter (k : ℕ) (t : Triple) : triS^[k] t = (t.1, t.2.1, t.2.2 + k * t.2.1) := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, Nat.zero_mul, Nat.add_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    show (t.1, t.2.1, t.2.2 + k * t.2.1 + t.2.1) = _
    rw [Nat.succ_mul, Nat.add_assoc]

theorem tri_key {a k : ℕ} (hk : k ≤ a) (l : ℕ) (t : Triple) :
    TLe (triS^[k] t) (triS^[l] (triF a t)) ∧ (triS^[k] t).2.2 + t.1 ≤ (triS^[l] (triF a t)).2.2 := by
  obtain ⟨e, n, v⟩ := t
  have h1 := Nat.mul_le_mul_right n hk
  rw [triS_iter, triS_iter]
  refine ⟨⟨le_rfl, Nat.le_add_right _ _, ?_⟩, ?_⟩ <;> (simp only [triF]; omega)

theorem tri_key_mark {a k : ℕ} (hk : k ≤ a) (l : ℕ) (t : Triple) :
    TLe (triS^[k] (triT a t)) (triS^[l] (triT a (triF a t))) := by
  obtain ⟨e, n, v⟩ := t
  have h1 := Nat.mul_le_mul_right n hk
  have h2 := Nat.mul_le_mul_left (a + 1) (Nat.le_add_right n e)
  rw [triS_iter, triS_iter]
  refine ⟨le_rfl, Nat.le_add_right _ _, ?_⟩
  simp only [triF, triT]
  omega

section Cells

variable (S : CellSys) (B a : ℕ)

/-- A triple at the place outside the cells, and zeros on the cells. -/
def atNone (t : Triple) : Option S.C → Triple
  | none => t
  | some _ => (0, 0, 0)

/-- The letter `B + 2` adds one to the value outside the cells. -/
def addOne (g : Option S.C → Triple) : Option S.C → Triple
  | none => ((g none).1, (g none).2.1, (g none).2.2 + 1)
  | some c => g (some c)

/-- The function of a letter on one number and the triples. -/
noncomputable def stF (x : ℕ) (s : ℕ × (Option S.C → Triple)) : ℕ × (Option S.C → Triple) :=
  if x = B + 2 then (3 * s.1 + 1, addOne S s.2)
  else if x = B + 3 then (s.1, atNone S ((s.2 none).1, (s.2 none).2.1, (s.2 none).2.2 + s.1))
  else if x = B then (s.1, fun o => triF a (s.2 o))
  else if x = B + 1 then (s.1, atNone S (triD a (s.2 none)))
  else (s.1, letV S (0, 0, 0) triA triS (triT a) x s.2)

variable {S B a}

theorem stF_e (s : ℕ × (Option S.C → Triple)) : stF S B a (B + 2) s = (3 * s.1 + 1, addOne S s.2) := if_pos rfl

theorem stF_k (s : ℕ × (Option S.C → Triple)) : stF S B a (B + 3) s =
    (s.1, atNone S ((s.2 none).1, (s.2 none).2.1, (s.2 none).2.2 + s.1)) := by
  unfold stF
  rw [if_neg (by omega), if_pos rfl]

theorem stF_f (s : ℕ × (Option S.C → Triple)) : stF S B a B s = (s.1, fun o => triF a (s.2 o)) := by
  unfold stF
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem stF_d (s : ℕ × (Option S.C → Triple)) :
    stF S B a (B + 1) s = (s.1, atNone S (triD a (s.2 none))) := by
  unfold stF
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem stF_other {x : ℕ} (h0 : x ≠ B) (h1 : x ≠ B + 1) (h2 : x ≠ B + 2) (h3 : x ≠ B + 3)
    (s : ℕ × (Option S.C → Triple)) :
    stF S B a x s = (s.1, letV S (0, 0, 0) triA triS (triT a) x s.2) := by
  unfold stF
  rw [if_neg h2, if_neg h3, if_neg h0, if_neg h1]

theorem stF_lt {x : ℕ} (h : x < B) (s : ℕ × (Option S.C → Triple)) :
    stF S B a x s = (s.1, letV S (0, 0, 0) triA triS (triT a) x s.2) :=
  stF_other (by omega) (by omega) (by omega) (by omega) s

theorem stF_word {w : List ℕ} (h : ∀ x ∈ w, x < B) (s : ℕ × (Option S.C → Triple)) :
    w.foldr (stF S B a) s = (s.1, actV S (0, 0, 0) triA triS (triT a) w s.2) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.foldr_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy), stF_lt (h x List.mem_cons_self)]
    rfl

/-- The unit outside the cells does not change. -/
theorem stF_unit (x : ℕ) (s : ℕ × (Option S.C → Triple)) : ((stF S B a x s).2 none).1 = (s.2 none).1 := by
  unfold stF
  split_ifs
  · rfl
  · rfl
  · rfl
  · rfl
  · show (if x = 2 then triS (triA (s.2 none) (s.2 (some S.start))) else triS (s.2 none)).1 = _
    split_ifs <;> rfl

theorem stF_unit_word (w : List ℕ) (s : ℕ × (Option S.C → Triple)) :
    ((w.foldr (stF S B a) s).2 none).1 = (s.2 none).1 := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [List.foldr_cons, stF_unit, ih]

/-- The function of a letter respects the order, and it keeps the gap outside the cells. -/
theorem letV_mono (x : ℕ) {g g' : Option S.C → Triple} (h : ∀ o, TLe (g o) (g' o)) {n : ℕ}
    (hn : (g none).2.2 + n ≤ (g' none).2.2) :
    (∀ o, TLe (letV S (0, 0, 0) triA triS (triT a) x g o) (letV S (0, 0, 0) triA triS (triT a) x g' o)) ∧
      (letV S (0, 0, 0) triA triS (triT a) x g none).2.2 + n ≤
        (letV S (0, 0, 0) triA triS (triT a) x g' none).2.2 := by
  classical
  have hS : ∀ {t t' : Triple}, TLe t t' → TLe (triS t) (triS t') := fun {t t'} h =>
    ⟨h.1, h.2.1, Nat.add_le_add h.2.2 h.2.1⟩
  have hA : ∀ {t t' s s' : Triple}, TLe t t' → TLe s s' → TLe (triA t s) (triA t' s') := fun h h' =>
    ⟨h.1, Nat.add_le_add h.2.1 h'.2.1, Nat.add_le_add h.2.2 h'.2.2⟩
  have hT : ∀ {t t' : Triple}, TLe t t' → TLe (triT a t) (triT a t') := fun {t t'} h =>
    ⟨h.1, h.2.1, Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h.2.2)
      (Nat.mul_le_mul_left (a + 1) h.2.1)) h.1⟩
  refine ⟨fun o => ?_, ?_⟩
  · cases o with
    | none =>
      show TLe (if x = 2 then _ else _) (if x = 2 then _ else _)
      split_ifs
      · exact hS (hA (h none) (h _))
      · exact hS (h none)
    | some c =>
      show TLe (if x = 2 ∨ x = 6 then (0, 0, 0) else if x = 5 then (if S.good c then triT a (g none) else (0, 0, 0))
        else match S.mv x c with
          | some d => triS (g (some d))
          | none => (0, 0, 0)) (if x = 2 ∨ x = 6 then (0, 0, 0) else if x = 5 then
            (if S.good c then triT a (g' none) else (0, 0, 0)) else match S.mv x c with
          | some d => triS (g' (some d))
          | none => (0, 0, 0))
      split_ifs
      · exact TLe.refl _
      · exact hT (h none)
      · exact TLe.refl _
      · cases S.mv x c with
        | none => exact TLe.refl _
        | some d => exact hS (h (some d))
  · have h1 := h none
    have h2 := h (some S.start)
    show (if x = 2 then triS (triA (g none) (g (some S.start))) else triS (g none)).2.2 + n ≤
      (if x = 2 then triS (triA (g' none) (g' (some S.start))) else triS (g' none)).2.2
    obtain ⟨_, b1, _⟩ := h1
    obtain ⟨_, b2, b3⟩ := h2
    split_ifs <;> (simp only [triS, triA]; omega)

theorem actV_mono (w : List ℕ) {g g' : Option S.C → Triple} (h : ∀ o, TLe (g o) (g' o)) {n : ℕ}
    (hn : (g none).2.2 + n ≤ (g' none).2.2) :
    (∀ o, TLe (actV S (0, 0, 0) triA triS (triT a) w g o) (actV S (0, 0, 0) triA triS (triT a) w g' o)) ∧
      (actV S (0, 0, 0) triA triS (triT a) w g none).2.2 + n ≤
        (actV S (0, 0, 0) triA triS (triT a) w g' none).2.2 := by
  induction w with
  | nil => exact ⟨h, hn⟩
  | cons x w ih => exact letV_mono x ih.1 ih.2

/-! ## The rules decrease -/

/-- The comparison of two states. The value outside the cells decreases by at least one. -/
def Down (s t : ℕ × (Option S.C → Triple)) : Prop :=
  s.1 ≤ t.1 ∧ (∀ o, TLe (s.2 o) (t.2 o)) ∧ (s.2 none).2.2 + 1 ≤ (t.2 none).2.2

/-- An exchange with one letter of fuel decreases. -/
theorem same_fuel {u v : List ℕ} (h : S.Same u v) (hv : v.length + 1 ≤ a) (g : Option S.C → Triple) :
    (∀ o, TLe (actV S (0, 0, 0) triA triS (triT a) v g o)
      (actV S (0, 0, 0) triA triS (triT a) u (fun o => triF a (g o)) o)) ∧
        (actV S (0, 0, 0) triA triS (triT a) v g none).2.2 + (g none).1 ≤
          (actV S (0, 0, 0) triA triS (triT a) u (fun o => triF a (g o)) none).2.2 := by
  classical
  have hσ : triS (0, 0, 0) = (0, 0, 0) := rfl
  cases h with
  | ord hu hv' _ _ h =>
    obtain ⟨h1, h2⟩ := actV_ord S (add := triA) (θ := triT a) hσ hu fun o => triF a (g o)
    obtain ⟨h3, h4⟩ := actV_ord S (add := triA) (θ := triT a) hσ hv' g
    have hk := tri_key (a := a) (k := v.length) (by omega) u.length (g none)
    refine ⟨fun o => ?_, by rw [h1, h3]; exact hk.2⟩
    cases o with
    | none => rw [h1, h3]; exact hk.1
    | some c =>
      rw [h2, h4, h c]
      cases S.path v c with
      | none => exact TLe.refl _
      | some d => exact (tri_key (a := a) (k := v.length) (by omega) u.length (g (some d))).1
  | @start u v hu hv' h =>
    rw [List.length_cons] at hv
    obtain ⟨h1, h2⟩ := actV_ord S (add := triA) (θ := triT a) hσ hu fun o => triF a (g o)
    obtain ⟨h3, h4⟩ := actV_ord S (add := triA) (θ := triT a) hσ hv' g
    have k1 := tri_key (a := a) (k := v.length) (by omega) u.length (g none)
    rw [← h1, ← h3] at k1
    have k2 : TLe (actV S (0, 0, 0) triA triS (triT a) v g (some S.start))
        (actV S (0, 0, 0) triA triS (triT a) u (fun o => triF a (g o)) (some S.start)) := by
      rw [h2, h4, h]
      cases S.path v S.start with
      | none => exact TLe.refl _
      | some d => exact (tri_key (a := a) (k := v.length) (by omega) u.length (g (some d))).1
    have e : ∀ (w : List ℕ) (y : Option S.C → Triple), actV S (0, 0, 0) triA triS (triT a) (2 :: w) y none =
        triS (triA (actV S (0, 0, 0) triA triS (triT a) w y none)
          (actV S (0, 0, 0) triA triS (triT a) w y (some S.start))) := fun w y =>
      letV_two_none S (actV S (0, 0, 0) triA triS (triT a) w y)
    obtain ⟨⟨c1, c2, c3⟩, c4⟩ := k1
    obtain ⟨_, d2, d3⟩ := k2
    refine ⟨fun o => ?_, ?_⟩
    · cases o with
      | none =>
        rw [e, e]
        exact ⟨c1, Nat.add_le_add c2 d2, Nat.add_le_add (Nat.add_le_add c3 d3) (Nat.add_le_add c2 d2)⟩
      | some c => exact TLe.refl _
    · rw [e, e]
      simp only [triS, triA]
      omega
  | @last u v b b' hu hv' hb hb' h =>
    rw [List.length_append, List.length_singleton] at hv
    obtain ⟨h1, h2⟩ := actV_last S (add := triA) (θ := triT a) hσ hb hu fun o => triF a (g o)
    obtain ⟨h3, h4⟩ := actV_last S (add := triA) (θ := triT a) hσ hb' hv' g
    have hk := tri_key (a := a) (k := v.length + 1) (by omega) (u.length + 1) (g none)
    refine ⟨fun o => ?_, by rw [h1, h3]; exact hk.2⟩
    cases o with
    | none => rw [h1, h3]; exact hk.1
    | some c =>
      rw [h2, h4]
      by_cases hc : b' = 5 ∧ S.At (S.path v c)
      · rw [if_pos hc, if_pos ((h c).2 hc)]
        exact tri_key_mark (by omega) _ _
      · rw [if_neg hc, if_neg fun h' => hc ((h c).1 h')]
        exact TLe.refl _

/-- The decrease. If the cells separate the rule `ρ`, then all rules of the system decrease the states. -/
theorem fuelRule_down (hsame : ∀ τ ∈ rs, S.Same τ.1 τ.2) (hsep : S.Sep ρ)
    (hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x < B) (ha : ∀ τ ∈ rs, τ.2.length + 1 ≤ a) (hΓ : ∀ x ∈ Γ, x < B)
    (hρ : ∀ x ∈ ρ.1 ++ ρ.2, x < B) {τ : List ℕ × List ℕ} (h : FuelRule rs Γ B ρ τ)
    {s : ℕ × (Option S.C → Triple)} (hs : (s.2 none).1 = 1) :
    Down (τ.2.foldr (stF S B a) s) (τ.1.foldr (stF S B a) s) := by
  classical
  obtain ⟨P, g⟩ := s
  dsimp only at hs
  have r1 : ∀ x ∈ ρ.1, x < B := fun x hx => hρ x (List.mem_append_left _ hx)
  have r2 : ∀ x ∈ ρ.2, x < B := fun x hx => hρ x (List.mem_append_right _ hx)
  have hσ : triS (0, 0, 0) = (0, 0, 0) := rfl
  cases h with
  | loop =>
    dsimp only
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, List.foldr_cons, stF_d, stF_word r1, stF_word r2, stF_k]
    obtain ⟨u, hu, hρu, hat⟩ := hsep
    rw [hρu]
    dsimp only
    obtain ⟨⟨h1, _⟩, _⟩ := actV_sep S (add := triA) (θ := triT a) hσ hu hat g
    obtain ⟨⟨_, h4⟩, h5⟩ := actV_sep S (add := triA) (θ := triT a) hσ hu hat (atNone S (triD a (g none)))
    rw [triS_iter, triS_iter] at h1
    rw [triS_iter] at h4
    refine ⟨le_rfl, fun o => ?_, ?_⟩
    · cases o with
      | none =>
        show TLe (actV S (0, 0, 0) triA triS (triT a) (2 :: (u ++ [6])) (atNone S (triD a (g none))) none)
          ((actV S (0, 0, 0) triA triS (triT a) (2 :: (u ++ [5])) g none).1,
            (actV S (0, 0, 0) triA triS (triT a) (2 :: (u ++ [5])) g none).2.1,
            (actV S (0, 0, 0) triA triS (triT a) (2 :: (u ++ [5])) g none).2.2 + P)
        rw [h4, h1]
        simp only [atNone, triS, triA, triT, triD, TLe]
        have e1 : (u.length + 1) * (2 * (g none).2.1) = 2 * (u.length * (g none).2.1) + 2 * (g none).2.1 := by ring
        have e2 : (u.length + 1) * (g none).2.1 = u.length * (g none).2.1 + (g none).2.1 := by ring
        have e3 : (a + 1) * (g none).2.1 = a * (g none).2.1 + (g none).2.1 := by ring
        refine ⟨le_rfl, by omega, by omega⟩
      | some c =>
        show TLe (actV S (0, 0, 0) triA triS (triT a) (2 :: (u ++ [6])) (atNone S (triD a (g none))) (some c)) (0, 0, 0)
        rw [h5]
        exact TLe.refl _
    · show (actV S (0, 0, 0) triA triS (triT a) (2 :: (u ++ [6])) (atNone S (triD a (g none))) none).2.2 + 1 ≤
        (actV S (0, 0, 0) triA triS (triT a) (2 :: (u ++ [5])) g none).2.2 + P
      rw [h4, h1]
      simp only [atNone, triS, triA, triT, triD]
      have e1 : (u.length + 1) * (2 * (g none).2.1) = 2 * (u.length * (g none).2.1) + 2 * (g none).2.1 := by ring
      have e2 : (u.length + 1) * (g none).2.1 = u.length * (g none).2.1 + (g none).2.1 := by ring
      have e3 : (a + 1) * (g none).2.1 = a * (g none).2.1 + (g none).2.1 := by ring
      omega
  | burn =>
    dsimp only
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, stF_f, stF_word r1, stF_word r1]
    have h1 := actV_mono (S := S) (a := a) ρ.1 (g := g) (g' := fun o => triF a (g o)) (n := 1) (fun o =>
      ⟨le_rfl, Nat.le_add_right _ _, by simp only [triF]; omega⟩) (by simp only [triF]; omega)
    exact ⟨le_rfl, h1.1, h1.2⟩
  | @use τ h =>
    dsimp only
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, stF_f,
      stF_word fun x hx => hrs τ h x (List.mem_append_left _ hx),
      stF_word fun x hx => hrs τ h x (List.mem_append_right _ hx)]
    have h1 := same_fuel (hsame τ h) (ha τ h) g
    rw [hs] at h1
    exact ⟨le_rfl, h1.1, h1.2⟩
  | @move x h =>
    dsimp only
    rw [List.foldr_cons, List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons, List.foldr_nil,
      stF_f, stF_lt (hΓ x h), stF_lt (hΓ x h), stF_f]
    have k1 : ∀ t : Triple, TLe (triF a (triS t)) (triS (triF a t)) := fun t =>
      ⟨le_rfl, le_rfl, by simp only [triF, triS]; omega⟩
    refine ⟨le_rfl, fun o => ?_, ?_⟩
    · cases o with
      | none =>
        show TLe (triF a (if x = 2 then triS (triA (g none) (g (some S.start))) else triS (g none)))
          (if x = 2 then triS (triA (triF a (g none)) (triF a (g (some S.start)))) else triS (triF a (g none)))
        have e1 : a * ((g none).2.1 + (g (some S.start)).2.1) =
          a * (g none).2.1 + a * (g (some S.start)).2.1 := by ring
        split_ifs
        · refine ⟨le_rfl, ?_, ?_⟩ <;> (simp only [triF, triS, triA]; omega)
        · exact k1 _
      | some c =>
        show TLe (triF a (if x = 2 ∨ x = 6 then (0, 0, 0) else if x = 5 then
            (if S.good c then triT a (g none) else (0, 0, 0)) else match S.mv x c with
              | some d => triS (g (some d))
              | none => (0, 0, 0)))
          (if x = 2 ∨ x = 6 then (0, 0, 0) else if x = 5 then
            (if S.good c then triT a (triF a (g none)) else (0, 0, 0)) else match S.mv x c with
              | some d => triS (triF a (g (some d)))
              | none => (0, 0, 0))
        have h0 : triF a (0, 0, 0) = (0, 0, 0) := by
          show (0, 0 + 0, 0 + a * 0 + 0) = _
          rw [Nat.mul_zero]
        split_ifs
        · rw [h0]; exact TLe.refl _
        · have e1 : (a + 1) * (g none).2.1 = a * (g none).2.1 + (g none).2.1 := by ring
          have e2 : (a + 1) * ((g none).2.1 + (g none).1) =
            a * (g none).2.1 + (g none).2.1 + (a * (g none).1 + (g none).1) := by ring
          refine ⟨le_rfl, le_rfl, ?_⟩
          simp only [triF, triT]
          omega
        · rw [h0]; exact TLe.refl _
        · cases S.mv x c with
          | none => rw [h0]; exact TLe.refl _
          | some d => exact k1 _
    · show (triF a (if x = 2 then triS (triA (g none) (g (some S.start))) else triS (g none))).2.2 + 1 ≤
        (if x = 2 then triS (triA (triF a (g none)) (triF a (g (some S.start)))) else triS (triF a (g none))).2.2
      have e1 : a * ((g none).2.1 + (g (some S.start)).2.1) =
        a * (g none).2.1 + a * (g (some S.start)).2.1 := by ring
      split_ifs <;> (simp only [triF, triS, triA]; omega)
  | double =>
    dsimp only
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons,
      List.foldr_nil, stF_f, stF_d, stF_d, stF_f, stF_f]
    have h0 : triF a (0, 0, 0) = (0, 0, 0) := by
      show (0, 0 + 0, 0 + a * 0 + 0) = _
      rw [Nat.mul_zero]
    have h1 : a * (2 * (g none).2.1) = 2 * (a * (g none).2.1) := by ring
    have h2 : a * (2 * (g none).2.1 + (g none).1) = 2 * (a * (g none).2.1) + a := by rw [hs]; ring
    have h3 : a * ((g none).2.1 + (g none).1) = a * (g none).2.1 + a := by rw [hs]; ring
    refine ⟨le_rfl, fun o => ?_, ?_⟩
    · cases o with
      | none =>
        refine ⟨le_rfl, ?_, ?_⟩ <;> (simp only [atNone, triF, triD]; omega)
      | some c =>
        show TLe (triF a (triF a (0, 0, 0))) (0, 0, 0)
        rw [h0, h0]
        exact TLe.refl _
    · simp only [atNone, triF, triD]
      omega
  | copy =>
    dsimp only
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons,
      List.foldr_nil, stF_e, stF_k, stF_k, stF_k, stF_e]
    refine ⟨le_rfl, fun o => ?_, ?_⟩
    · cases o with
      | none =>
        refine ⟨le_rfl, le_rfl, ?_⟩
        simp only [atNone, addOne]
        omega
      | some c => exact TLe.refl _
    · simp only [atNone, addOne]
      omega
  | drop =>
    dsimp only
    rw [List.foldr_cons, List.foldr_nil, stF_e]
    refine ⟨?_, fun o => ?_, ?_⟩
    · dsimp only
      omega
    · cases o with
      | none => exact ⟨le_rfl, le_rfl, Nat.le_succ _⟩
      | some c => exact TLe.refl _
    · exact le_rfl

/-! ## The states as vectors -/

variable (S) in
/-- The numbers of a state. The place `(none, 0)` holds the first number of the state. -/
def enc (s : ℕ × (Option S.C → Triple)) : Option S.C × Fin 3 → ℕ
  | (none, 0) => s.1
  | (some c, 0) => (s.2 (some c)).1
  | (o, 1) => (s.2 o).2.1
  | (o, 2) => (s.2 o).2.2

variable (S) in
/-- The state of a vector. The unit outside the cells is one. -/
def dec (y : Option S.C × Fin 3 → ℕ) : ℕ × (Option S.C → Triple) :=
  (y (none, 0), fun o => match o with
    | none => (1, y (none, 1), y (none, 2))
    | some c => (y (some c, 0), y (some c, 1), y (some c, 2)))

theorem enc_dec (y : Option S.C × Fin 3 → ℕ) : enc S (dec S y) = y := by
  funext p
  obtain ⟨o, i⟩ := p
  cases o <;> fin_cases i <;> rfl

theorem dec_enc {s : ℕ × (Option S.C → Triple)} (h : (s.2 none).1 = 1) : dec S (enc S s) = s := by
  obtain ⟨P, g⟩ := s
  refine Prod.ext rfl (funext fun o => ?_)
  cases o with
  | none => exact Prod.ext h.symm rfl
  | some c => rfl

theorem foldr_enc (w : List ℕ) (y : Option S.C × Fin 3 → ℕ) :
    w.foldr (fun x y => enc S (stF S B a x (dec S y))) y = enc S (w.foldr (stF S B a) (dec S y)) := by
  induction w with
  | nil => exact (enc_dec y).symm
  | cons x w ih =>
    rw [List.foldr_cons, ih, List.foldr_cons, dec_enc]
    rw [stF_unit_word]
    rfl

/-- Three linear forms. -/
def TripleForm {ι : Type} [Fintype ι] (t : (ι → ℕ) → Triple) : Prop :=
  LinForm (fun y => (t y).1) ∧ LinForm (fun y => (t y).2.1) ∧ LinForm fun y => (t y).2.2

theorem dec_form [Fintype S.C] (o : Option S.C) : TripleForm fun y => (dec S y).2 o := by
  classical
  cases o with
  | none => exact ⟨LinForm.const 1, LinForm.coord (none, 1), LinForm.coord (none, 2)⟩
  | some c => exact ⟨LinForm.coord (some c, 0), LinForm.coord (some c, 1), LinForm.coord (some c, 2)⟩

theorem stF_form [Fintype S.C] (x : ℕ) : LinForm (fun y => (stF S B a x (dec S y)).1) ∧
    ∀ o, TripleForm fun y => (stF S B a x (dec S y)).2 o := by
  classical
  have hP : LinForm fun y : Option S.C × Fin 3 → ℕ => (dec S y).1 := LinForm.coord (none, 0)
  have hg := dec_form (S := S)
  have hz : TripleForm fun _ : Option S.C × Fin 3 → ℕ => ((0, 0, 0) : Triple) :=
    ⟨LinForm.const 0, LinForm.const 0, LinForm.const 0⟩
  have hS : ∀ {t : (Option S.C × Fin 3 → ℕ) → Triple}, TripleForm t → TripleForm fun y => triS (t y) := fun h =>
    ⟨h.1, h.2.1, h.2.2.add h.2.1⟩
  by_cases h2 : x = B + 2
  · subst h2
    simp only [stF_e]
    refine ⟨(hP.mul 3).add (LinForm.const 1), fun o => ?_⟩
    cases o with
    | none => exact ⟨(hg none).1, (hg none).2.1, (hg none).2.2.add (LinForm.const 1)⟩
    | some c => exact hg (some c)
  by_cases h3 : x = B + 3
  · subst h3
    simp only [stF_k]
    refine ⟨hP, fun o => ?_⟩
    cases o with
    | none => exact ⟨(hg none).1, (hg none).2.1, (hg none).2.2.add hP⟩
    | some c => exact hz
  by_cases h0 : x = B
  · subst h0
    simp only [stF_f]
    exact ⟨hP, fun o => ⟨(hg o).1, (hg o).2.1.add (hg o).1,
      ((hg o).2.2.add ((hg o).2.1.mul a)).add (hg o).1⟩⟩
  by_cases h1 : x = B + 1
  · subst h1
    simp only [stF_d]
    refine ⟨hP, fun o => ?_⟩
    cases o with
    | none => exact ⟨(hg none).1, (hg none).2.1.mul 2, ((hg none).2.2.mul 4).add ((hg none).2.1.mul a)⟩
    | some c => exact hz
  simp only [stF_other h0 h1 h2 h3]
  refine ⟨hP, fun o => ?_⟩
  cases o with
  | none =>
    show TripleForm fun y => if x = 2 then triS (triA ((dec S y).2 none) ((dec S y).2 (some S.start)))
      else triS ((dec S y).2 none)
    by_cases h : x = 2
    · simp only [if_pos h]
      exact hS (t := fun y => triA ((dec S y).2 none) ((dec S y).2 (some S.start)))
        ⟨(hg none).1, (hg none).2.1.add (hg _).2.1, (hg none).2.2.add (hg _).2.2⟩
    · simp only [if_neg h]
      exact hS (hg none)
  | some c =>
    show TripleForm fun y => if x = 2 ∨ x = 6 then (0, 0, 0) else if x = 5 then
      (if S.good c then triT a ((dec S y).2 none) else (0, 0, 0)) else match S.mv x c with
        | some d => triS ((dec S y).2 (some d))
        | none => (0, 0, 0)
    by_cases h : x = 2 ∨ x = 6
    · simp only [if_pos h]
      exact hz
    by_cases h' : x = 5
    · by_cases hc : S.good c
      · simp only [if_neg h, if_pos h', if_pos hc]
        exact ⟨(hg none).1, (hg none).2.1,
          (((hg none).2.2.mul 3).add ((hg none).2.1.mul (a + 1))).add (hg none).1⟩
      · simp only [if_neg h, if_pos h', if_neg hc]
        exact hz
    · simp only [if_neg h, if_neg h']
      cases S.mv x c with
      | none => exact hz
      | some d => exact hS (hg (some d))

/-- The interpretation. If a finite system of cells gives both sides of each exchange the same reading and
separates `ρ`, then a monotone matrix interpretation over the natural numbers orients all rules. -/
theorem fuel_orients_of_cells (hsame : ∀ τ ∈ rs, S.Same τ.1 τ.2) (hsep : S.Sep ρ)
    (hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x < B) (hΓ : ∀ x ∈ Γ, x < B) (hρ : ∀ x ∈ ρ.1 ++ ρ.2, x < B) :
    ∃ (D : ℕ) (I : Interpretation ℕ strSig (D + 1)), I.IsMonotone {0} ∧
      ∀ τ ∈ fuelSys rs Γ B ρ, I.Orients {0} 1 (strT τ.1) (strT τ.2) := by
  classical
  haveI := S.finite
  haveI := Fintype.ofFinite S.C
  obtain ⟨a, ha⟩ := exists_length_bound rs
  refine exists_interpretation_of_forms (ι := Option S.C × Fin 3) (none, 2)
    (F := fun x y => enc S (stF S B a x (dec S y))) (fun x p => ?_) (fun x y => ?_) fun τ hτ y => ?_
  · obtain ⟨h1, h2⟩ := stF_form (S := S) (B := B) (a := a) x
    obtain ⟨o, i⟩ := p
    fin_cases i
    · cases o with
      | none => exact h1
      | some c => exact (h2 (some c)).1
    · cases o with
      | none => exact (h2 none).2.1
      | some c => exact (h2 (some c)).2.1
    · cases o with
      | none => exact (h2 none).2.2
      | some c => exact (h2 (some c)).2.2
  · show ((stF S B a x (dec S y)).2 none).2.2 + 1 ≤ ((stF S B a x (dec S (y + Pi.single (none, 2) 1))).2 none).2.2
    have e1 : ∀ p : Option S.C × Fin 3, p ≠ (none, 2) → (y + Pi.single (none, 2) 1 : _ → ℕ) p = y p := fun p hp => by
      rw [Pi.add_apply, Pi.single_eq_of_ne hp, add_zero]
    have e2 : (y + Pi.single (none, 2) 1 : _ → ℕ) ((none, 2) : Option S.C × Fin 3) = y (none, 2) + 1 := by
      rw [Pi.add_apply, Pi.single_eq_same]
    have hP : (dec S (y + Pi.single (none, 2) 1)).1 = (dec S y).1 := e1 _ (by simp)
    have hn : (dec S (y + Pi.single (none, 2) 1)).2 none = (1, y (none, 1), y (none, 2) + 1) := by
      show (1, (y + Pi.single (none, 2) 1 : _ → ℕ) (none, 1), (y + Pi.single (none, 2) 1 : _ → ℕ) (none, 2)) = _
      rw [e1 _ (by simp), e2]
    have hc : ∀ c, (dec S (y + Pi.single (none, 2) 1)).2 (some c) = (dec S y).2 (some c) := fun c => by
      show ((y + Pi.single (none, 2) 1 : _ → ℕ) (some c, 0), (y + Pi.single (none, 2) 1 : _ → ℕ) (some c, 1),
        (y + Pi.single (none, 2) 1 : _ → ℕ) (some c, 2)) = (y (some c, 0), y (some c, 1), y (some c, 2))
      rw [e1 _ (by simp), e1 _ (by simp), e1 _ (by simp)]
    have hn' : (dec S y).2 none = (1, y (none, 1), y (none, 2)) := rfl
    have hle : ∀ o, TLe ((dec S y).2 o) ((dec S (y + Pi.single (none, 2) 1)).2 o) := fun o => by
      cases o with
      | none => rw [hn, hn']; exact ⟨le_rfl, le_rfl, Nat.le_succ _⟩
      | some c => rw [hc]; exact TLe.refl _
    by_cases h2 : x = B + 2
    · subst h2
      rw [stF_e, stF_e]
      show ((dec S y).2 none).2.2 + 1 + 1 ≤ ((dec S (y + Pi.single (none, 2) 1)).2 none).2.2 + 1
      rw [hn, hn']
    by_cases h3 : x = B + 3
    · subst h3
      rw [stF_k, stF_k]
      show ((dec S y).2 none).2.2 + (dec S y).1 + 1 ≤ ((dec S (y + Pi.single (none, 2) 1)).2 none).2.2 +
        (dec S (y + Pi.single (none, 2) 1)).1
      rw [hn, hn', hP]
      dsimp only
      omega
    by_cases h0 : x = B
    · subst h0
      rw [stF_f, stF_f]
      show (triF a ((dec S y).2 none)).2.2 + 1 ≤ (triF a ((dec S (y + Pi.single (none, 2) 1)).2 none)).2.2
      rw [hn, hn']
      simp only [triF]
      omega
    by_cases h1 : x = B + 1
    · subst h1
      rw [stF_d, stF_d]
      show (triD a ((dec S y).2 none)).2.2 + 1 ≤ (triD a ((dec S (y + Pi.single (none, 2) 1)).2 none)).2.2
      rw [hn, hn']
      simp only [triD]
      omega
    rw [stF_other h0 h1 h2 h3, stF_other h0 h1 h2 h3]
    exact (letV_mono (a := a) x hle (n := 1) (by rw [hn, hn'])).2
  · rw [foldr_enc, foldr_enc]
    obtain ⟨h1, h2, h3⟩ := fuelRule_down (a := a) hsame hsep hrs ha hΓ hρ (mem_fuelSys.1 hτ)
      (s := dec S y) rfl
    refine ⟨fun p => ?_, h3⟩
    obtain ⟨o, i⟩ := p
    fin_cases i
    · cases o with
      | none => exact h1
      | some c => exact (h2 (some c)).1
    · cases o with
      | none => exact (h2 none).2.1
      | some c => exact (h2 (some c)).2.1
    · cases o with
      | none => exact (h2 none).2.2
      | some c => exact (h2 (some c)).2.2

end Cells

end ObservationBoundary.Meta.MatrixTermination
