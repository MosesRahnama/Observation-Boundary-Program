/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.TriangularGrowth
import ObservationBoundary.Meta.MatrixTermination.RunArcticRemoval

set_option autoImplicit false

/-!
# Arctic interpretations that orient all rules

If a finite system of cells separates the input rule, then an arctic interpretation orients all rules of the system of
`RunPasses.lean` strictly. Its entries are `⊥` and multiples of one positive element, and its vectors are `⊥`. In the
other direction, an arctic interpretation with vectors `⊥` that orients all rules strictly gives a linear bound for the
number of steps. The entries are in an Archimedean linearly ordered group, for example in the integers.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open ArcticInterpretation

/-! ## The strict order -/

section Order

variable {Γ : Type*} [LinearOrder Γ]

/-- The strict comparison of two entries: the first entry is larger, or both entries are `⊥`. -/
def SAbove (a b : WithBot Γ) : Prop := b < a ∨ (a = ⊥ ∧ b = ⊥)

theorem SAbove.bot : SAbove (⊥ : WithBot Γ) ⊥ := Or.inr ⟨rfl, rfl⟩

theorem SAbove.le {a a' b : WithBot Γ} (h : SAbove a b) (h' : a ≤ a') : SAbove a' b := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (h.trans_le h')
  · by_cases h3 : a' = ⊥
    · exact Or.inr ⟨h3, h2⟩
    · rw [h2]
      exact Or.inl (bot_lt_iff_ne_bot.2 h3)

theorem SAbove.sup {a a' b b' : WithBot Γ} (h : SAbove a b) (h' : SAbove a' b') : SAbove (a ⊔ a') (b ⊔ b') := by
  rcases h with h | ⟨h1, h2⟩
  · rcases h' with h' | ⟨h1', h2'⟩
    · exact Or.inl (max_lt_max h h')
    · rw [h1', h2', sup_bot_eq, sup_bot_eq]
      exact Or.inl h
  · rw [h1, h2, bot_sup_eq, bot_sup_eq]
    exact h'

variable [AddCommGroup Γ] [IsOrderedAddMonoid Γ]

/-- A larger summand gives a strict comparison. -/
theorem SAbove.gap {a b : WithBot Γ} (h : b ≤ a) {k l : Γ} (hkl : l < k) :
    SAbove (a + (k : WithBot Γ)) (b + (l : WithBot Γ)) := by
  cases a with
  | bot =>
    rw [le_bot_iff.1 h, WithBot.bot_add, WithBot.bot_add]
    exact SAbove.bot
  | coe a =>
    cases b with
    | bot =>
      rw [WithBot.bot_add]
      exact Or.inl (WithBot.bot_lt_coe _)
    | coe b =>
      rw [← WithBot.coe_add, ← WithBot.coe_add]
      exact Or.inl (WithBot.coe_lt_coe.2 (add_lt_add_of_le_of_lt (WithBot.coe_le_coe.1 h) hkl))

theorem SAbove.gap_zero {a b : WithBot Γ} (h : b ≤ a) {k : Γ} (hk : 0 < k) : SAbove (a + (k : WithBot Γ)) b := by
  have h1 := SAbove.gap h hk
  rwa [WithBot.coe_zero, add_zero] at h1

end Order

/-! ## Maxima of coordinates -/

section Forms

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {ι : Type} [Fintype ι]

/-- A maximum of coordinates with added coefficients. Each coefficient is `⊥` or an element between zero and `k`. -/
def MaxForm (k : Γ) (g : (ι → WithBot Γ) → WithBot Γ) : Prop :=
  ∃ r : ι → WithBot Γ, (∀ j, r j = ⊥ ∨ (0 ≤ r j ∧ r j ≤ k)) ∧ ∀ y, g y = Finset.univ.sup fun j => r j + y j

omit [IsOrderedAddMonoid Γ] in
theorem MaxForm.bot (k : Γ) : MaxForm k fun _ : ι → WithBot Γ => ⊥ :=
  ⟨fun _ => ⊥, fun _ => Or.inl rfl, fun y => by simp only [WithBot.bot_add, Finset.sup_bot]⟩

omit [IsOrderedAddMonoid Γ] in
theorem MaxForm.coord [DecidableEq ι] (i : ι) : MaxForm (0 : Γ) fun y : ι → WithBot Γ => y i := by
  refine ⟨fun j => if j = i then 0 else ⊥, fun j => ?_, fun y => ?_⟩
  · dsimp only
    by_cases h : j = i
    · rw [if_pos h]
      exact Or.inr ⟨le_rfl, le_rfl⟩
    · exact Or.inl (if_neg h)
  · refine le_antisymm ?_ (Finset.sup_le fun j _ => ?_)
    · have h1 := Finset.le_sup (f := fun j => (if j = i then (0 : WithBot Γ) else ⊥) + y j) (Finset.mem_univ i)
      dsimp only at h1
      rwa [if_pos rfl, zero_add] at h1
    · dsimp only
      by_cases h : j = i
      · rw [if_pos h, zero_add, h]
      · rw [if_neg h, WithBot.bot_add]
        exact bot_le

theorem MaxForm.sup {k : Γ} {g g' : (ι → WithBot Γ) → WithBot Γ} (h : MaxForm k g) (h' : MaxForm k g') :
    MaxForm k fun y => g y ⊔ g' y := by
  obtain ⟨r, h1, h2⟩ := h
  obtain ⟨r', h1', h2'⟩ := h'
  refine ⟨fun j => r j ⊔ r' j, fun j => ?_, fun y => ?_⟩
  · dsimp only
    rcases le_total (r j) (r' j) with h | h
    · rw [sup_eq_right.2 h]
      exact h1' j
    · rw [sup_eq_left.2 h]
      exact h1 j
  · show g y ⊔ g' y = _
    rw [h2, h2', ← Finset.sup_sup]
    refine Finset.sup_congr rfl fun j _ => ?_
    show (r j + y j) ⊔ (r' j + y j) = (r j ⊔ r' j) + y j
    rcases le_total (r j) (r' j) with h | h
    · rw [sup_eq_right.2 h, sup_eq_right.2 (add_le_add_right h _)]
    · rw [sup_eq_left.2 h, sup_eq_left.2 (add_le_add_right h _)]

theorem MaxForm.add {k l : Γ} (hl : 0 ≤ l) {g : (ι → WithBot Γ) → WithBot Γ} (h : MaxForm k g) :
    MaxForm (k + l) fun y => g y + (l : WithBot Γ) := by
  obtain ⟨r, h1, h2⟩ := h
  refine ⟨fun j => r j + (l : WithBot Γ), fun j => ?_, fun y => ?_⟩
  · rcases h1 j with h | ⟨h, h'⟩
    · left
      show r j + (l : WithBot Γ) = ⊥
      rw [h, WithBot.bot_add]
    · right
      refine ⟨add_nonneg h (WithBot.coe_nonneg.2 hl), ?_⟩
      rw [WithBot.coe_add]
      exact add_le_add_right h' _
  · show g y + (l : WithBot Γ) = _
    rw [h2]
    refine (Finset.comp_sup_eq_sup_comp_of_is_total (fun a : WithBot Γ => a + (l : WithBot Γ))
      (fun a b hab => add_le_add_right hab _) (WithBot.bot_add _)).trans (Finset.sup_congr rfl fun j _ => ?_)
    show r j + y j + (l : WithBot Γ) = r j + (l : WithBot Γ) + y j
    rw [add_right_comm]

omit [IsOrderedAddMonoid Γ] in
theorem MaxForm.mono {k k' : Γ} (hk : k ≤ k') {g : (ι → WithBot Γ) → WithBot Γ} (h : MaxForm k g) : MaxForm k' g := by
  obtain ⟨r, h1, h2⟩ := h
  exact ⟨r, fun j => (h1 j).imp id fun h => ⟨h.1, h.2.trans (WithBot.coe_le_coe.2 hk)⟩, h2⟩

omit [IsOrderedAddMonoid Γ] in
/-- Functions with maxima as coordinates give an arctic interpretation with vectors `⊥`. The columns of the matrix of a
word are the values of the word at the unit vectors. -/
theorem exists_arctic_of_forms [DecidableEq ι] (i₀ : ι) {k : Γ} {F : ℕ → (ι → WithBot Γ) → ι → WithBot Γ}
    (hF : ∀ a i, MaxForm k fun y => F a y i) (h0 : ∀ a y, y i₀ ≤ F a y i₀) :
    ∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)) (e : Fin (D + 1) ≃ ι),
      (∀ a i j, I.mat a i j = ⊥ ∨ (0 ≤ I.mat a i j ∧ I.mat a i j ≤ k)) ∧ (∀ a, 0 ≤ I.mat a 0 0) ∧
        (∀ a i, I.const a i = ⊥) ∧
          ∀ w i j, I.wmat w i j = w.foldr F (fun m => if m = e j then 0 else ⊥) (e i) := by
  choose r h1 h2 using hF
  replace h2 : ∀ (a : ℕ) (i : ι) (y : ι → WithBot Γ), F a y i = Finset.univ.sup fun j => r a i j + y j := h2
  obtain ⟨D, e, he⟩ := exists_first i₀
  let I : ArcticInterpretation Γ (D + 1) := ⟨fun a => Matrix.of fun i j => r a (e i) (e j), fun _ => ⊥⟩
  have hsup : ∀ f : ι → WithBot Γ, (Finset.univ.sup fun m : Fin (D + 1) => f (e m)) = Finset.univ.sup f := fun f => by
    refine le_antisymm (Finset.sup_le fun m _ => Finset.le_sup (f := f) (Finset.mem_univ _))
      (Finset.sup_le fun j _ => ?_)
    have h := Finset.le_sup (f := fun m : Fin (D + 1) => f (e m)) (Finset.mem_univ (e.symm j))
    dsimp only at h
    rwa [Equiv.apply_symm_apply] at h
  refine ⟨D, I, e, fun a i j => h1 a (e i) (e j), fun a => ?_, fun a i => rfl, fun w i j => ?_⟩
  · show 0 ≤ r a (e 0) (e 0)
    rw [he]
    have h3 := h0 a fun m => if m = i₀ then 0 else ⊥
    rw [if_pos rfl, h2] at h3
    refine h3.trans (Finset.sup_le fun j _ => ?_)
    by_cases h : j = i₀
    · rw [if_pos h, h, add_zero]
    · rw [if_neg h, WithBot.add_bot]
      exact bot_le
  · induction w generalizing i with
    | nil =>
      show (if i = j then (0 : WithBot Γ) else ⊥) = if e i = e j then 0 else ⊥
      by_cases h : i = j
      · rw [if_pos h, if_pos (congrArg e h)]
      · rw [if_neg h, if_neg fun h' => h (e.injective h')]
    | cons a w ih =>
      show (Finset.univ.sup fun m => r a (e i) (e m) + I.wmat w m j) = F a (w.foldr F _) (e i)
      rw [h2, ← hsup]
      exact Finset.sup_congr rfl fun m _ => by rw [ih]

end Forms

/-! ## The states -/

/-- Two entries, and one entry for each cell. -/
structure AState (C V : Type*) where
  x : V
  h : V
  c : C → V

section States

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (S : CellSys) (B : ℕ) (γ : Γ)

/-- The multiples of the positive element `γ`. -/
def gmul (n : ℕ) : WithBot Γ := ((n • γ : Γ) : WithBot Γ)

/-- The function of a letter. The entry `h` is the value behind a head, and a letter of fuel adds more behind a head
than in front of it. -/
noncomputable def ast (a : ℕ) (t : AState S.C (WithBot Γ)) : AState S.C (WithBot Γ) :=
  if a = B then ⟨t.x + gmul γ 1, t.h + gmul γ 5, fun c => t.c c + gmul γ 5⟩
  else if a = B + 1 then ⟨t.x + gmul γ 2, t.x + gmul γ 2, fun _ => ⊥⟩
  else if a = B + 2 then ⟨t.h, t.h, fun _ => ⊥⟩
  else if a = B + 3 then ⟨t.x + gmul γ 1, t.x + gmul γ 1, fun _ => ⊥⟩
  else if a = B + 4 then ⟨t.x + gmul γ 2, t.h + gmul γ 2, fun _ => ⊥⟩
  else if a = 2 then ⟨t.x ⊔ t.c S.start, t.x ⊔ t.c S.start, fun _ => ⊥⟩
  else ⟨t.x, t.h, cellV S ⊥ [a] (t.h + gmul γ 1) t.c⟩

variable {S B γ}

omit [IsOrderedAddMonoid Γ] in
theorem ast_fuel (t : AState S.C (WithBot Γ)) :
    ast S B γ B t = ⟨t.x + gmul γ 1, t.h + gmul γ 5, fun c => t.c c + gmul γ 5⟩ := if_pos rfl

omit [IsOrderedAddMonoid Γ] in
theorem ast_copy (t : AState S.C (WithBot Γ)) :
    ast S B γ (B + 1) t = ⟨t.x + gmul γ 2, t.x + gmul γ 2, fun _ => ⊥⟩ := by
  unfold ast
  rw [if_neg (by omega), if_pos rfl]

omit [IsOrderedAddMonoid Γ] in
theorem ast_forward (t : AState S.C (WithBot Γ)) : ast S B γ (B + 2) t = ⟨t.h, t.h, fun _ => ⊥⟩ := by
  unfold ast
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

omit [IsOrderedAddMonoid Γ] in
theorem ast_backward (t : AState S.C (WithBot Γ)) :
    ast S B γ (B + 3) t = ⟨t.x + gmul γ 1, t.x + gmul γ 1, fun _ => ⊥⟩ := by
  unfold ast
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

omit [IsOrderedAddMonoid Γ] in
theorem ast_pay (t : AState S.C (WithBot Γ)) :
    ast S B γ (B + 4) t = ⟨t.x + gmul γ 2, t.h + gmul γ 2, fun _ => ⊥⟩ := by
  unfold ast
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

omit [IsOrderedAddMonoid Γ] in
theorem ast_start (h : 2 < B) (t : AState S.C (WithBot Γ)) :
    ast S B γ 2 t = ⟨t.x ⊔ t.c S.start, t.x ⊔ t.c S.start, fun _ => ⊥⟩ := by
  unfold ast
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

omit [IsOrderedAddMonoid Γ] in
theorem ast_other {a : ℕ} (h0 : a ≠ B) (h1 : a ≠ B + 1) (h2 : a ≠ B + 2) (h3 : a ≠ B + 3) (h4 : a ≠ B + 4)
    (h5 : a ≠ 2) (t : AState S.C (WithBot Γ)) :
    ast S B γ a t = ⟨t.x, t.h, cellV S ⊥ [a] (t.h + gmul γ 1) t.c⟩ := by
  unfold ast
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]

omit [IsOrderedAddMonoid Γ] in
theorem ast_word {w : List ℕ} (h : ∀ x ∈ w, x < B) (h2 : ∀ x ∈ w, x ≠ 2) (t : AState S.C (WithBot Γ)) :
    w.foldr (ast S B γ) t = ⟨t.x, t.h, cellV S ⊥ w (t.h + gmul γ 1) t.c⟩ := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx := h x List.mem_cons_self
    have hw2 : ∀ y ∈ w, y ≠ 2 := fun y hy => h2 y (List.mem_cons_of_mem _ hy)
    rw [List.foldr_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hw2,
      ast_other (by omega) (by omega) (by omega) (by omega) (by omega) (h2 x List.mem_cons_self)]
    dsimp only
    rw [cellV_cons hw2]

theorem gmul_lt (hγ : 0 < γ) {m n : ℕ} (h : m < n) : m • γ < n • γ := nsmul_lt_nsmul_left hγ h

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem gmul_add (m n : ℕ) : gmul γ m + gmul γ n = gmul γ (m + n) := by
  unfold gmul
  rw [← WithBot.coe_add, ← add_nsmul]

/-- The strict comparison of two states. -/
def ADown (s t : AState S.C (WithBot Γ)) : Prop := SAbove t.x s.x ∧ SAbove t.h s.h ∧ ∀ c, SAbove (t.c c) (s.c c)

variable {rs : List (List ℕ × List ℕ)} {Δ : List ℕ} {ρ : List ℕ × List ℕ}

/-- If the cells separate the rule `ρ`, then all rules decrease the states strictly. -/
theorem passRule_arctic (hγ : 0 < γ) (hsame : ∀ τ ∈ rs, S.Same τ.1 τ.2) (hsep : S.Sep ρ)
    (hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x < B) (hΔ : ∀ x ∈ Δ, x < B) (hρ : ∀ x ∈ ρ.1 ++ ρ.2, x < B)
    {τ : List ℕ × List ℕ} (h : PassRule rs Δ B ρ τ) {t : AState S.C (WithBot Γ)} (ht : t.x ≤ t.h) :
    ADown (τ.2.foldr (ast S B γ) t) (τ.1.foldr (ast S B γ) t) := by
  have z : ∀ c : S.C, SAbove ((fun _ => ⊥ : S.C → WithBot Γ) c) ((fun _ => ⊥ : S.C → WithBot Γ) c) := fun _ =>
    SAbove.bot
  have gap : ∀ {a b : WithBot Γ}, b ≤ a → ∀ {m n : ℕ}, m < n → SAbove (a + gmul γ n) (b + gmul γ m) :=
    fun h _ _ hmn => SAbove.gap h (gmul_lt hγ hmn)
  have gap0 : ∀ (a : WithBot Γ) {n : ℕ}, 0 < n → SAbove (a + gmul γ n) a := fun a n hn =>
    SAbove.gap_zero le_rfl (by have := gmul_lt hγ hn; rwa [zero_nsmul] at this)
  -- the fuel adds a constant to the value of each cell
  have fuel : ∀ w (m : WithBot Γ) (g : S.C → WithBot Γ), cellV S ⊥ w (m + gmul γ 5) (fun c => g c + gmul γ 5) =
      fun c => cellV S ⊥ w m g c + gmul γ 5 := fun w m g =>
    cellV_map (S := S) (fun a : WithBot Γ => a + gmul γ 5) (WithBot.bot_add _) w m g
  have swap : ∀ a : WithBot Γ, a + gmul γ 5 + gmul γ 1 = a + gmul γ 1 + gmul γ 5 := fun a => add_right_comm _ _ _
  cases h with
  | enter =>
    obtain ⟨u, hu, rfl, _⟩ := hsep
    have hB : 2 < B := hρ 2 (List.mem_append_left _ List.mem_cons_self)
    have r2 : ∀ x ∈ u ++ [6], x < B := fun x hx => hρ x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have n2 : ∀ x ∈ u ++ [6], x ≠ 2 := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact (hu x hx).1
      · rw [List.mem_singleton.1 hx]
        decide
    dsimp only
    rw [List.foldr_cons, ast_word r2 n2, ast_start hB, List.foldr_cons, List.foldr_nil, ast_backward]
    dsimp only
    rw [cellV_unmarked hu, sup_bot_eq]
    exact ⟨gap0 _ one_pos, gap0 _ one_pos, z⟩
  | leave =>
    obtain ⟨u, hu, rfl, hat⟩ := hsep
    have hB : 2 < B := hρ 2 (List.mem_append_left _ List.mem_cons_self)
    have r2 : ∀ x ∈ u ++ [5], x < B := fun x hx => hρ x (List.mem_append_left _ (List.mem_cons_of_mem _ hx))
    have n2 : ∀ x ∈ u ++ [5], x ≠ 2 := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact (hu x hx).1
      · rw [List.mem_singleton.1 hx]
        decide
    dsimp only
    rw [List.foldr_cons, List.foldr_nil, ast_forward, List.foldr_cons, ast_word r2 n2, ast_start hB]
    dsimp only
    rw [cellV_marked hu hat]
    exact ⟨(gap0 _ one_pos).le le_sup_right, (gap0 _ one_pos).le le_sup_right, z⟩
  | @use τ hτ =>
    dsimp only
    have hs := hsame τ hτ
    have r1 : ∀ x ∈ τ.1, x < B := fun x hx => hrs τ hτ x (List.mem_append_left _ hx)
    have r2 : ∀ x ∈ τ.2, x < B := fun x hx => hrs τ hτ x (List.mem_append_right _ hx)
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, ast_fuel]
    rcases hs.shape with ⟨h1, h2⟩ | ⟨⟨u, hu, hu2⟩, ⟨v, hv, hv2⟩⟩
    · rw [ast_word r1 h1, ast_word r2 h2]
      dsimp only
      rw [swap, fuel, ← cellV_same hs]
      exact ⟨gap0 _ one_pos, gap0 _ (by decide), fun c => gap0 _ (by decide)⟩
    · have hB : 2 < B := r1 2 (by rw [hu]; exact List.mem_cons_self)
      have hs' : S.Same (2 :: u) (2 :: v) := by
        rw [← hu, ← hv]
        exact hs
      have r1' : ∀ x ∈ u, x < B := fun x hx => r1 x (by rw [hu]; exact List.mem_cons_of_mem _ hx)
      have r2' : ∀ x ∈ v, x < B := fun x hx => r2 x (by rw [hv]; exact List.mem_cons_of_mem _ hx)
      rw [hu, hv, List.foldr_cons, List.foldr_cons, ast_word r1' hu2, ast_word r2' hv2, ast_start hB, ast_start hB]
      dsimp only
      rw [swap, fuel, ← cellV_same_start hs']
      exact ⟨(gap0 _ one_pos).sup (gap0 _ (by decide)), (gap0 _ one_pos).sup (gap0 _ (by decide)), z⟩
  | @move x hx hx2 =>
    have hxB := hΔ x hx
    dsimp only
    rw [List.foldr_cons, List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons, List.foldr_cons,
      List.foldr_nil, ast_fuel, ast_fuel,
      ast_other (by omega) (by omega) (by omega) (by omega) (by omega) hx2,
      ast_other (by omega) (by omega) (by omega) (by omega) (by omega) hx2, ast_fuel]
    dsimp only
    rw [swap, swap, fuel, fuel]
    exact ⟨gap0 _ one_pos, gap0 _ (by decide), fun c => gap0 _ (by decide)⟩
  | copy =>
    dsimp only
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons,
      List.foldr_nil, ast_fuel, ast_forward, ast_forward, ast_copy, ast_copy]
    dsimp only
    rw [add_assoc, gmul_add]
    exact ⟨gap le_rfl (by decide), gap le_rfl (by decide), z⟩
  | turn =>
    dsimp only
    rw [List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons, List.foldr_nil, ast_backward, ast_pay,
      ast_forward]
    dsimp only
    exact ⟨gap ht (by decide), gap ht (by decide), z⟩
  | back =>
    dsimp only
    rw [List.foldr_cons, List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons, List.foldr_nil, ast_fuel,
      ast_backward, ast_backward, ast_copy]
    dsimp only
    exact ⟨gap le_rfl (by decide), gap le_rfl (by decide), z⟩

theorem gmul_nonneg (hγ : 0 < γ) (n : ℕ) : 0 ≤ gmul γ n := WithBot.coe_nonneg.2 (nsmul_nonneg hγ.le n)

/-- The order of the first two entries holds behind each letter. -/
theorem ast_le (hγ : 0 < γ) (a : ℕ) {t : AState S.C (WithBot Γ)} (ht : t.x ≤ t.h) :
    (ast S B γ a t).x ≤ (ast S B γ a t).h := by
  unfold ast
  split_ifs
  · exact add_le_add ht (WithBot.coe_le_coe.2 (nsmul_le_nsmul_left hγ.le (by decide)))
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact add_le_add_right ht _
  · exact le_rfl
  · exact ht

end States

/-! ## The coordinates -/

/-- The coordinates of the states. -/
inductive AIdx (C : Type)
  | x
  | h
  | c (c : C)

instance {C : Type} [Finite C] : Finite (AIdx C) := by
  refine Finite.of_injective (β := Fin 2 ⊕ C) (fun i => match i with
    | .x => Sum.inl 0
    | .h => Sum.inl 1
    | .c c => Sum.inr c) fun i j h => ?_
  cases i <;> cases j <;> simp_all

/-- The entries of a state. -/
def aEnc {C : Type} {V : Type*} (t : AState C V) : AIdx C → V
  | .x => t.x
  | .h => t.h
  | .c c => t.c c

/-- The state of a vector. -/
def aDec {C : Type} {V : Type*} [Max V] (y : AIdx C → V) : AState C V := ⟨y .x, y .x ⊔ y .h, fun c => y (.c c)⟩

theorem aDec_aEnc {C : Type} {V : Type*} [SemilatticeSup V] {t : AState C V} (ht : t.x ≤ t.h) : aDec (aEnc t) = t := by
  show (⟨t.x, t.x ⊔ t.h, t.c⟩ : AState C V) = t
  rw [sup_eq_right.2 ht]

section Interpretation

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {S : CellSys} {B : ℕ} {γ : Γ}

/-- All coordinates behind a letter are maxima of coordinates with coefficients of at most `5 • γ`. -/
theorem ast_form [Fintype (AIdx S.C)] [DecidableEq (AIdx S.C)] (hγ : 0 < γ) (a : ℕ) (i : AIdx S.C) :
    MaxForm (5 • γ) fun y : AIdx S.C → WithBot Γ => aEnc (ast S B γ a (aDec y)) i := by
  classical
  have n0 : ∀ n : ℕ, 0 ≤ n • γ := fun n => nsmul_nonneg hγ.le n
  have gmul' : ∀ {n : ℕ}, n ≤ 5 → ∀ {g : (AIdx S.C → WithBot Γ) → WithBot Γ}, MaxForm (0 : Γ) g →
      MaxForm (5 • γ) fun y => g y + gmul γ n := fun hn _ hg =>
    (hg.add (n0 _)).mono (by rw [zero_add]; exact nsmul_le_nsmul_left hγ.le hn)
  have co : ∀ i : AIdx S.C, MaxForm (0 : Γ) fun y : AIdx S.C → WithBot Γ => y i := MaxForm.coord
  have z0 : ∀ {g : (AIdx S.C → WithBot Γ) → WithBot Γ}, MaxForm (0 : Γ) g → MaxForm (5 • γ) g := fun h =>
    h.mono (n0 5)
  have hh : MaxForm (0 : Γ) fun y : AIdx S.C → WithBot Γ => y .x ⊔ y .h := (co .x).sup (co .h)
  have hd : MaxForm (0 : Γ) fun y : AIdx S.C → WithBot Γ => y .x ⊔ y (.c S.start) := (co .x).sup (co _)
  have bo : MaxForm (5 • γ) fun _ : AIdx S.C → WithBot Γ => ⊥ := MaxForm.bot _
  by_cases h0 : a = B
  · subst h0
    simp only [ast_fuel]
    cases i with
    | x => exact gmul' (by decide) (co _)
    | h => exact gmul' le_rfl hh
    | c c => exact gmul' le_rfl (co _)
  by_cases h1 : a = B + 1
  · subst h1
    simp only [ast_copy]
    cases i with
    | x => exact gmul' (by decide) (co _)
    | h => exact gmul' (by decide) (co _)
    | c c => exact bo
  by_cases h2 : a = B + 2
  · subst h2
    simp only [ast_forward]
    cases i with
    | x => exact z0 hh
    | h => exact z0 hh
    | c c => exact bo
  by_cases h3 : a = B + 3
  · subst h3
    simp only [ast_backward]
    cases i with
    | x => exact gmul' (by decide) (co _)
    | h => exact gmul' (by decide) (co _)
    | c c => exact bo
  by_cases h4 : a = B + 4
  · subst h4
    simp only [ast_pay]
    cases i with
    | x => exact gmul' (by decide) (co _)
    | h => exact gmul' (by decide) hh
    | c c => exact bo
  by_cases h5 : a = 2
  · simp only [ast, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
    cases i with
    | x => exact z0 hd
    | h => exact z0 hd
    | c c => exact bo
  · simp only [ast_other h0 h1 h2 h3 h4 h5]
    cases i with
    | x => exact z0 (co _)
    | h => exact z0 hh
    | c c =>
      show MaxForm (5 • γ) fun y : AIdx S.C → WithBot Γ =>
        cellV S ⊥ [a] (y .x ⊔ y .h + gmul γ 1) (fun d => y (.c d)) c
      simp only [cellV_single]
      by_cases e1 : a = 2 ∨ a = 6
      · simp only [if_pos e1]
        exact bo
      by_cases e2 : a = 5
      · by_cases e3 : S.good c
        · simp only [if_neg e1, if_pos e2, if_pos e3]
          exact gmul' (by decide) hh
        · simp only [if_neg e1, if_pos e2, if_neg e3]
          exact bo
      · simp only [if_neg e1, if_neg e2]
        cases S.mv a c with
        | none => exact bo
        | some d => exact z0 (co _)

theorem foldr_aEnc (hγ : 0 < γ) {w : List ℕ} (hw : w ≠ []) (y : AIdx S.C → WithBot Γ) :
    w.foldr (fun a y => aEnc (ast S B γ a (aDec y))) y = aEnc (w.foldr (ast S B γ) (aDec y)) ∧
      (w.foldr (ast S B γ) (aDec y)).x ≤ (w.foldr (ast S B γ) (aDec y)).h := by
  induction w with
  | nil => exact absurd rfl hw
  | cons a w ih =>
    rw [List.foldr_cons, List.foldr_cons]
    by_cases h : w = []
    · subst h
      exact ⟨rfl, ast_le hγ a le_sup_left⟩
    · obtain ⟨h1, h2⟩ := ih h
      rw [h1, aDec_aEnc h2]
      exact ⟨rfl, ast_le hγ a h2⟩

variable (γ) in
/-- One arctic interpretation orients every rule strictly. All its vectors are `⊥`, each entry of the matrices is `⊥` or
between zero and `5 • γ`, and the first entry of the matrix of each letter is at least zero. -/
def SmallArctic (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)),
    (∀ a i j, I.mat a i j = ⊥ ∨ (0 ≤ I.mat a i j ∧ I.mat a i j ≤ ((5 • γ : Γ) : WithBot Γ))) ∧
      (∀ a, 0 ≤ I.mat a 0 0) ∧ (∀ a i, I.const a i = ⊥) ∧ ∀ ρ ∈ rs, I.Strict ρ.1 ρ.2

omit [IsOrderedAddMonoid Γ] in
/-- The vector of a word is `⊥` if the vectors of the letters are `⊥`. -/
theorem wconst_bot {D : ℕ} {I : ArcticInterpretation Γ D} (h : ∀ a i, I.const a i = ⊥) (w : List ℕ) :
    I.wconst w = ⊥ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show avec (I.mat a) (I.wconst w) ⊔ I.const a = ⊥
    rw [ih, avec_bot, show I.const a = ⊥ from funext (h a), sup_bot_eq]

theorem _root_.ObservationBoundary.Meta.MatrixTermination.CellSys.Same.ne_nil {u v : List ℕ} (h : S.Same u v) : v ≠ [] := by
  cases h with
  | ord _ _ _ h _ => exact h
  | start _ _ _ => exact List.cons_ne_nil _ _
  | last _ _ _ _ _ => exact fun h => absurd (List.append_eq_nil_iff.1 h).2 (List.cons_ne_nil _ _)

/-- If a finite system of cells gives both sides of each exchange the same reading and
separates `ρ`, then an arctic interpretation orients all rules strictly. -/
theorem pass_arctic_of_cells (hγ : 0 < γ) {rs : List (List ℕ × List ℕ)} {Δ : List ℕ} {ρ : List ℕ × List ℕ}
    (hsame : ∀ τ ∈ rs, S.Same τ.1 τ.2) (hsep : S.Sep ρ) (hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x < B)
    (hΔ : ∀ x ∈ Δ, x < B) (hρ : ∀ x ∈ ρ.1 ++ ρ.2, x < B) : SmallArctic γ (passSys rs Δ B ρ) := by
  classical
  haveI := S.finite
  haveI := Fintype.ofFinite (AIdx S.C)
  obtain ⟨D, I, e, h1, h2, h3, h4⟩ := exists_arctic_of_forms (AIdx.x : AIdx S.C)
    (F := fun a y => aEnc (ast S B γ a (aDec y))) (fun a i => ast_form (S := S) (B := B) hγ a i) (fun a y => by
      show y .x ≤ (ast S B γ a (aDec y)).x
      have hy : y .x ≤ y .x ⊔ y .h := le_sup_left
      have ad : ∀ (b : WithBot Γ) n, b ≤ b + gmul γ n := fun b n => le_add_of_nonneg_right (gmul_nonneg hγ n)
      unfold ast
      split_ifs
      · exact ad _ _
      · exact ad _ _
      · exact hy
      · exact ad _ _
      · exact ad _ _
      · exact le_sup_left
      · exact le_rfl)
  refine ⟨D, I, h1, h2, h3, fun τ hτ => ⟨fun i j => ?_, fun i => Or.inr ⟨?_, ?_⟩⟩⟩
  · have hne : τ.1 ≠ [] ∧ τ.2 ≠ [] := by
      have hR := mem_passSys.1 hτ
      obtain ⟨u, _, hu, _⟩ := hsep
      cases hR with
      | enter => exact ⟨List.cons_ne_nil _ _, by rw [hu]; exact List.cons_ne_nil _ _⟩
      | leave => exact ⟨by rw [hu]; exact List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
      | @use σ hσ =>
        exact ⟨fun h => absurd (List.append_eq_nil_iff.1 h).2 (List.cons_ne_nil _ _), (hsame σ hσ).ne_nil⟩
      | move _ _ => exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
      | copy => exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
      | turn => exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
      | back => exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
    rw [h4, h4, (foldr_aEnc hγ hne.1 _).1, (foldr_aEnc hγ hne.2 _).1]
    obtain ⟨d1, d2, d3⟩ := passRule_arctic (S := S) hγ hsame hsep hrs hΔ hρ (mem_passSys.1 hτ)
      (t := aDec fun m : AIdx S.C => if m = e j then (0 : WithBot Γ) else ⊥) le_sup_left
    cases e i with
    | x => exact d1
    | h => exact d2
    | c c => exact d3 c
  · rw [wconst_bot h3]
    rfl
  · rw [wconst_bot h3]
    rfl

end Interpretation

/-! ## A linear bound for the number of steps -/

section Bound

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

variable (Γ) in
/-- One arctic interpretation orients every rule strictly. All its vectors are `⊥`, and the first entry of the matrix of
each letter is at least zero. -/
def ArcticOriented (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)), (∀ a, 0 ≤ I.mat a 0 0) ∧ (∀ a i, I.const a i = ⊥) ∧
    ∀ ρ ∈ rs, I.Strict ρ.1 ρ.2

omit [IsOrderedAddMonoid Γ] in
theorem SmallArctic.oriented {γ : Γ} {rs : List (List ℕ × List ℕ)} (h : SmallArctic γ rs) : ArcticOriented Γ rs := by
  obtain ⟨D, I, _, h1, h2, h3⟩ := h
  exact ⟨D, I, h1, h2, h3⟩

/-- Finitely many strict comparisons have a common positive gap. -/
theorem exists_arctic_gap {ι : Type} [Fintype ι] [Nonempty ι] {γ : Γ} (hγ : 0 < γ) {f g : ι → WithBot Γ}
    (h : ∀ i, SAbove (f i) (g i)) : ∃ ε : Γ, 0 < ε ∧ ∀ i, g i + (ε : WithBot Γ) ≤ f i := by
  have h1 : ∀ i, ∃ ε : Γ, 0 < ε ∧ g i + (ε : WithBot Γ) ≤ f i := fun i => by
    rcases h i with h2 | ⟨_, h3⟩
    · cases hg : g i with
      | bot => exact ⟨γ, hγ, by rw [WithBot.bot_add]; exact bot_le⟩
      | coe b =>
        cases hf : f i with
        | bot =>
          rw [hf, hg] at h2
          exact absurd h2 (not_lt_bot)
        | coe a =>
          rw [hf, hg, WithBot.coe_lt_coe] at h2
          refine ⟨a - b, sub_pos.2 h2, ?_⟩
          rw [← WithBot.coe_add, add_sub_cancel]
    · exact ⟨γ, hγ, by rw [h3, WithBot.bot_add]; exact bot_le⟩
  choose ε h2 h3 using h1
  refine ⟨Finset.univ.inf' Finset.univ_nonempty ε, (Finset.lt_inf'_iff _).2 fun i _ => h2 i, fun i => ?_⟩
  exact (add_le_add_left (WithBot.coe_le_coe.2 (Finset.inf'_le ε (Finset.mem_univ i))) _).trans (h3 i)

/-- A gap between two matrices is a gap between the products with a vector. -/
theorem avec_gap {D : ℕ} {M N : ArcMat Γ D} {ε : Γ} (h : ∀ i j, N i j + (ε : WithBot Γ) ≤ M i j)
    (x : Fin D → WithBot Γ) (i : Fin D) : avec N x i + (ε : WithBot Γ) ≤ avec M x i := by
  refine ((Finset.comp_sup_eq_sup_comp_of_is_total (fun a : WithBot Γ => a + (ε : WithBot Γ))
    (fun a b hab => add_le_add_right hab _) (WithBot.bot_add _)).le).trans (Finset.sup_le fun k _ => ?_)
  show N i k + x k + (ε : WithBot Γ) ≤ avec M x i
  rw [add_right_comm]
  exact (add_le_add_right (h i k) _).trans (le_avec M x i k)

/-- A gap between two vectors is a gap between the products with a matrix. -/
theorem avec_gap_right {D : ℕ} (M : ArcMat Γ D) {ε : Γ} {x y : Fin D → WithBot Γ}
    (h : ∀ i, y i + (ε : WithBot Γ) ≤ x i) (i : Fin D) : avec M y i + (ε : WithBot Γ) ≤ avec M x i := by
  refine ((Finset.comp_sup_eq_sup_comp_of_is_total (fun a : WithBot Γ => a + (ε : WithBot Γ))
    (fun a b hab => add_le_add_right hab _) (WithBot.bot_add _)).le).trans (Finset.sup_le fun k _ => ?_)
  show M i k + y k + (ε : WithBot Γ) ≤ avec M x i
  rw [add_assoc]
  exact (add_le_add_left (h k) _).trans (le_avec M x i k)

/-- An arctic interpretation with vectors `⊥` over an Archimedean group that orients
every rule strictly gives a linear bound for the number of steps. -/
theorem ArcticOriented.stepBound [Archimedean Γ] {rs : List (List ℕ × List ℕ)} (h : ArcticOriented Γ rs) :
    StepBound rs 1 := by
  obtain ⟨D, I, h1, h2, h3⟩ := h
  have e1 : ∀ w x, I.eval w x = avec (I.wmat w) x := fun w x => by rw [eval_eq, wconst_bot h2, sup_bot_eq]
  have e2 : ∀ (a : ℕ) w x, I.eval (a :: w) x = avec (I.mat a) (I.eval w x) := fun a w x => by
    show avec (I.mat a) (I.eval w x) ⊔ I.const a = _
    rw [show I.const a = ⊥ from funext (h2 a), sup_bot_eq]
  have hk : KeepsFirst I := fun a => Or.inl (h1 a)
  let z : Fin (D + 1) → WithBot Γ := fun _ => 0
  have pos : ∀ w, 0 ≤ I.eval w z 0 := fun w => hk.word (x := z) le_rfl w
  intro Δ
  -- a system without rules has no steps
  by_cases hne : rs = []
  · refine ⟨0, fun n s _ hs => ?_⟩
    by_contra h4
    obtain ⟨x, y, τ, hτ, _⟩ := hs 0 (by omega)
    rw [hne] at hτ
    exact List.not_mem_nil hτ
  -- the first rule gives a positive element
  obtain ⟨γ, hγ⟩ : ∃ γ : Γ, 0 < γ := by
    obtain ⟨ρ, hρ⟩ := List.exists_mem_of_ne_nil rs hne
    have h4 : I.eval ρ.2 z 0 < I.eval ρ.1 z 0 := by
      rcases Strict.strictVal I (h3 ρ hρ) z le_rfl 0 with h5 | ⟨h5, _⟩
      · exact h5
      · exact absurd h5 (ne_bot_of_le_ne_bot (WithBot.coe_ne_bot (a := (0 : Γ))) (pos _))
    have h5 := (pos ρ.2).trans_lt h4
    cases h6 : I.eval ρ.1 z 0 with
    | bot =>
      rw [h6] at h5
      exact absurd h5 not_lt_bot
    | coe a =>
      rw [h6, ← WithBot.coe_zero, WithBot.coe_lt_coe] at h5
      exact ⟨a, h5⟩
  -- a common gap of all rules
  obtain ⟨ε, hε, h4⟩ : ∃ ε : Γ, 0 < ε ∧ ∀ ρ ∈ rs, ∀ i j, I.wmat ρ.2 i j + (ε : WithBot Γ) ≤ I.wmat ρ.1 i j := by
    clear hne
    induction rs with
    | nil => exact ⟨γ, hγ, fun ρ hρ => absurd hρ List.not_mem_nil⟩
    | cons ρ rs ih =>
      obtain ⟨ε, hε, h5⟩ := ih fun σ hσ => h3 σ (List.mem_cons_of_mem _ hσ)
      obtain ⟨ε', hε', h6⟩ := exists_arctic_gap (ι := Fin (D + 1) × Fin (D + 1)) hγ
        (f := fun p => I.wmat ρ.1 p.1 p.2) (g := fun p => I.wmat ρ.2 p.1 p.2)
        fun p => (h3 ρ List.mem_cons_self).1 p.1 p.2
      refine ⟨min ε ε', lt_min hε hε', fun σ hσ i j => ?_⟩
      rcases List.mem_cons.1 hσ with rfl | hσ
      · exact (add_le_add_left (WithBot.coe_le_coe.2 (min_le_right _ _)) _).trans (h6 (i, j))
      · exact (add_le_add_left (WithBot.coe_le_coe.2 (min_le_left _ _)) _).trans (h5 σ hσ i j)
  -- each step lowers the value
  have step : ∀ {u v : List ℕ}, StrStep rs u v → I.eval v z 0 + (ε : WithBot Γ) ≤ I.eval u z 0 := by
    rintro u v ⟨x, y, τ, hτ, rfl, rfl⟩
    rw [arctic_eval_append, arctic_eval_append, arctic_eval_append, arctic_eval_append]
    have h5 : ∀ i, I.eval τ.2 (I.eval y z) i + (ε : WithBot Γ) ≤ I.eval τ.1 (I.eval y z) i := fun i => by
      rw [e1 τ.2, e1 τ.1]
      exact avec_gap (h4 τ hτ) _ i
    generalize I.eval τ.2 (I.eval y z) = p at h5 ⊢
    generalize I.eval τ.1 (I.eval y z) = q at h5 ⊢
    suffices h6 : ∀ i, I.eval x p i + (ε : WithBot Γ) ≤ I.eval x q i from h6 0
    induction x with
    | nil => exact h5
    | cons a x ih =>
      intro i
      rw [e2, e2]
      exact avec_gap_right _ ih i
  -- the values have a linear bound
  obtain ⟨C, hC, h5⟩ : ∃ C : Γ, 0 ≤ C ∧ ∀ a ∈ Δ, ∀ i j, I.mat a i j ≤ (C : WithBot Γ) := by
    clear step h4 pos
    induction Δ with
    | nil => exact ⟨0, le_rfl, fun a ha => absurd ha List.not_mem_nil⟩
    | cons a Δ ih =>
      obtain ⟨C, hC, h5⟩ := ih
      have h6 : ∀ p : Fin (D + 1) × Fin (D + 1), ∃ c : Γ, I.mat a p.1 p.2 ≤ (c : WithBot Γ) := fun p => by
        cases h7 : I.mat a p.1 p.2 with
        | bot => exact ⟨0, bot_le⟩
        | coe c => exact ⟨c, le_rfl⟩
      choose c hc using h6
      refine ⟨max C (Finset.univ.sup' Finset.univ_nonempty c), hC.trans (le_max_left _ _), fun b hb i j => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact (hc (i, j)).trans (WithBot.coe_le_coe.2
          ((Finset.le_sup' c (Finset.mem_univ (i, j))).trans (le_max_right _ _)))
      · exact (h5 b hb i j).trans (WithBot.coe_le_coe.2 (le_max_left _ _))
  have bound : ∀ w : List ℕ, (∀ x ∈ w, x ∈ Δ) → ∀ i, I.eval w z i ≤ ((w.length • C : Γ) : WithBot Γ) := by
    intro w
    induction w with
    | nil =>
      intro _ i
      show (0 : WithBot Γ) ≤ _
      rw [List.length_nil, zero_nsmul, WithBot.coe_zero]
    | cons a w ih =>
      intro hw i
      rw [e2, List.length_cons, succ_nsmul', WithBot.coe_add]
      exact avec_le fun k => add_le_add (h5 a (hw a List.mem_cons_self) i k)
        (ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) k)
  obtain ⟨K, hK⟩ := Archimedean.arch C hε
  refine ⟨K, fun n s hs hd => ?_⟩
  have key : ∀ k ≤ n, ((k • ε : Γ) : WithBot Γ) + I.eval (s k) z 0 ≤ I.eval (s 0) z 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [zero_nsmul, WithBot.coe_zero, zero_add]
    | succ k ih =>
      intro hk'
      refine le_trans ?_ (ih (by omega))
      rw [succ_nsmul, WithBot.coe_add, add_assoc, add_comm (ε : WithBot Γ)]
      exact add_le_add_left (step (hd k hk')) _
  have h6 : ((n • ε : Γ) : WithBot Γ) ≤ (((s 0).length • C : Γ) : WithBot Γ) :=
    ((le_add_of_nonneg_right (pos _)).trans (key n le_rfl)).trans (bound _ hs 0)
  have h7 : n • ε ≤ ((s 0).length * K) • ε := by
    refine (WithBot.coe_le_coe.1 h6).trans ?_
    rw [mul_nsmul]
    exact (nsmul_le_nsmul_right hK _).trans_eq (by rw [← mul_nsmul, ← mul_nsmul, Nat.mul_comm])
  have h8 : n ≤ (s 0).length * K := by
    by_contra h9
    exact absurd (nsmul_lt_nsmul_left hε (not_le.1 h9)) (not_lt.2 h7)
  rw [pow_one, Nat.mul_comm K]
  exact h8.trans (Nat.mul_le_mul_right K (Nat.le_succ _))

end Bound

end ObservationBoundary.Meta.MatrixTermination
