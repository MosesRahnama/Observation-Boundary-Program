/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.RunRemoval
import ObservationBoundary.Meta.MatrixTermination.ArcticStringRemoval

set_option autoImplicit false

/-!
# Arctic matrices and the removal of one rule

The fixed system `rs` of `RunRemoval.lean` serves for arctic matrices as well. A finite system of cells that separates
the two sides of a rule gives an arctic interpretation with the entries `⊥`, zero and `γ`. If the two sides are
convertible, then an interpretation that orients `rs` weakly gives both sides the same matrix and the same vector. So no
algorithm decides if an arctic interpretation of some dimension orients the rules of `rs` weakly and a given rule
strictly. The theorem has no hypothesis about another undecidable problem.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open ArcticInterpretation

/-! ## The interpretation of a finite system of cells -/

section Cells

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (S : CellSys) (γ : Γ) {D : ℕ}

open scoped Classical in
/-- The entry of a letter for two places. -/
noncomputable def arcCell (a : ℕ) : Option S.C → Option S.C → WithBot Γ
  | none, none => 0
  | none, some d => if a = 2 ∧ d = S.start then 0 else ⊥
  | some c, none => if a = 5 ∧ S.good c then (γ : WithBot Γ) else ⊥
  | some c, some d => if (a ≠ 2 ∧ a ≠ 5 ∧ a ≠ 6) ∧ S.mv a c = some d then 0 else ⊥

/-- The arctic interpretation of the cells. All vectors are `⊥`. -/
noncomputable def cellArc (e : Fin (D + 1) ≃ Option S.C) : ArcticInterpretation Γ (D + 1) where
  mat := fun a => Matrix.of fun i j => arcCell S γ a (e i) (e j)
  const := fun _ => ⊥

omit [IsOrderedAddMonoid Γ] in
/-- The product with the matrix of a letter is the function of the letter on the cells. -/
theorem cellArc_avec (e : Fin (D + 1) ≃ Option S.C) (a : ℕ) (g : Option S.C → WithBot Γ) (i : Fin (D + 1)) :
    avec ((cellArc S γ e).mat a) (fun k => g (e k)) i =
      letV S ⊥ (· ⊔ ·) id (fun x => (γ : WithBot Γ) + x) a g (e i) := by
  classical
  have hle : ∀ (o : Option S.C), arcCell S γ a (e i) o + g o ≤ avec ((cellArc S γ e).mat a) (fun k => g (e k)) i := by
    intro o
    have h1 := le_avec ((cellArc S γ e).mat a) (fun k => g (e k)) i (e.symm o)
    have h2 : (cellArc S γ e).mat a i (e.symm o) = arcCell S γ a (e i) o := by
      show arcCell S γ a (e i) (e (e.symm o)) = _
      rw [Equiv.apply_symm_apply]
    rwa [h2, Equiv.apply_symm_apply] at h1
  have hup : ∀ {c : WithBot Γ}, (∀ o, arcCell S γ a (e i) o + g o ≤ c) →
      avec ((cellArc S γ e).mat a) (fun k => g (e k)) i ≤ c := fun h => avec_le fun k => h (e k)
  cases hi : e i with
  | none =>
    rw [hi] at hle hup
    show _ = if a = 2 then g none ⊔ g (some S.start) else g none
    have h0 : g none ≤ avec ((cellArc S γ e).mat a) (fun k => g (e k)) i := by
      have h1 := hle none
      rwa [show arcCell S γ a none none = 0 from rfl, zero_add] at h1
    by_cases h2 : a = 2
    · rw [if_pos h2]
      refine le_antisymm (hup fun o => ?_) (sup_le h0 ?_)
      · cases o with
        | none =>
          rw [show arcCell S γ a none none = 0 from rfl, zero_add]
          exact le_sup_left
        | some d =>
          show (if a = 2 ∧ d = S.start then 0 else ⊥) + g (some d) ≤ _
          split_ifs with h
          · rw [zero_add, h.2]
            exact le_sup_right
          · rw [WithBot.bot_add]
            exact bot_le
      · have h1 := hle (some S.start)
        rwa [show arcCell S γ a none (some S.start) = 0 from if_pos ⟨h2, rfl⟩, zero_add] at h1
    · rw [if_neg h2]
      refine le_antisymm (hup fun o => ?_) h0
      cases o with
      | none => rw [show arcCell S γ a none none = 0 from rfl, zero_add]
      | some d =>
        rw [show arcCell S γ a none (some d) = ⊥ from if_neg fun h => h2 h.1, WithBot.bot_add]
        exact bot_le
  | some c =>
    rw [hi] at hle hup
    show _ = if a = 2 ∨ a = 6 then ⊥ else if a = 5 then (if S.good c then (γ : WithBot Γ) + g none else ⊥)
      else match S.mv a c with
        | some d => id (g (some d))
        | none => ⊥
    by_cases h5 : a = 5
    · rw [if_neg (by omega), if_pos h5]
      by_cases hc : S.good c
      · rw [if_pos hc]
        refine le_antisymm (hup fun o => ?_) ?_
        · cases o with
          | none =>
            rw [show arcCell S γ a (some c) none = (γ : WithBot Γ) from if_pos ⟨h5, hc⟩]
          | some d =>
            rw [show arcCell S γ a (some c) (some d) = ⊥ from if_neg fun h => h.1.2.1 h5, WithBot.bot_add]
            exact bot_le
        · have h1 := hle none
          rwa [show arcCell S γ a (some c) none = (γ : WithBot Γ) from if_pos ⟨h5, hc⟩] at h1
      · rw [if_neg hc]
        refine le_bot_iff.1 (hup fun o => ?_)
        cases o with
        | none => rw [show arcCell S γ a (some c) none = ⊥ from if_neg fun h => hc h.2, WithBot.bot_add]
        | some d =>
          rw [show arcCell S γ a (some c) (some d) = ⊥ from if_neg fun h => h.1.2.1 h5, WithBot.bot_add]
    · by_cases h26 : a = 2 ∨ a = 6
      · rw [if_pos h26]
        refine le_bot_iff.1 (hup fun o => ?_)
        cases o with
        | none => rw [show arcCell S γ a (some c) none = ⊥ from if_neg fun h => h5 h.1, WithBot.bot_add]
        | some d =>
          rw [show arcCell S γ a (some c) (some d) = ⊥ from if_neg fun h => h26.elim h.1.1 h.1.2.2, WithBot.bot_add]
      · rw [if_neg h26, if_neg h5]
        have hord : a ≠ 2 ∧ a ≠ 5 ∧ a ≠ 6 := by omega
        cases hm : S.mv a c with
        | none =>
          refine le_bot_iff.1 (hup fun o => ?_)
          cases o with
          | none => rw [show arcCell S γ a (some c) none = ⊥ from if_neg fun h => h5 h.1, WithBot.bot_add]
          | some d =>
            rw [show arcCell S γ a (some c) (some d) = ⊥ from
              if_neg fun h => Option.some_ne_none d (h.2.symm.trans hm), WithBot.bot_add]
        | some d' =>
          refine le_antisymm (hup fun o => ?_) ?_
          · cases o with
            | none =>
              rw [show arcCell S γ a (some c) none = ⊥ from if_neg fun h => h5 h.1, WithBot.bot_add]
              exact bot_le
            | some d =>
              by_cases hd : d = d'
              · subst hd
                rw [show arcCell S γ a (some c) (some d) = 0 from if_pos ⟨hord, hm⟩, zero_add]
                exact le_rfl
              · rw [show arcCell S γ a (some c) (some d) = ⊥ from if_neg fun h =>
                  hd (Option.some.inj (hm.symm.trans h.2)).symm, WithBot.bot_add]
                exact bot_le
          · have h1 := hle (some d')
            rwa [show arcCell S γ a (some c) (some d') = 0 from if_pos ⟨hord, hm⟩, zero_add] at h1

omit [IsOrderedAddMonoid Γ] in
open scoped Classical in
/-- The columns of the matrix of a word are the values of the word at the unit vectors. -/
theorem cellArc_wmat (e : Fin (D + 1) ≃ Option S.C) (w : List ℕ) (i j : Fin (D + 1)) :
    (cellArc S γ e).wmat w i j = actV S ⊥ (· ⊔ ·) id (fun x => (γ : WithBot Γ) + x) w
      (fun o => if o = e j then 0 else ⊥) (e i) := by
  induction w generalizing i with
  | nil =>
    show (if i = j then (0 : WithBot Γ) else ⊥) = if e i = e j then 0 else ⊥
    by_cases h : i = j
    · rw [if_pos h, if_pos (congrArg e h)]
    · rw [if_neg h, if_neg fun h' => h (e.injective h')]
  | cons a w ih =>
    show avec ((cellArc S γ e).mat a) (fun k => (cellArc S γ e).wmat w k j) i = letV S _ _ _ _ a _ (e i)
    rw [show (fun k => (cellArc S γ e).wmat w k j) = fun k => actV S ⊥ (· ⊔ ·) id
      (fun x => (γ : WithBot Γ) + x) w (fun o => if o = e j then 0 else ⊥) (e k) from funext ih]
    exact cellArc_avec S γ e a _ i

omit [IsOrderedAddMonoid Γ] in
theorem cellArc_wconst (e : Fin (D + 1) ≃ Option S.C) (w : List ℕ) : (cellArc S γ e).wconst w = ⊥ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show avec ((cellArc S γ e).mat a) ((cellArc S γ e).wconst w) ⊔ ⊥ = ⊥
    rw [ih, avec_bot, sup_bot_eq]

omit [IsOrderedAddMonoid Γ] in
/-- The interpretation. A finite system of cells that separates a rule gives a small arctic
interpretation. It orients the exchanges weakly and the rule strictly. -/
theorem arctic_of_cells {rs : List (List ℕ × List ℕ)} (hrs : ∀ τ ∈ rs, S.Same τ.1 τ.2) {ρ : List ℕ × List ℕ}
    (hρ : S.Sep ρ) {γ : Γ} (hγ : 0 < γ) : ∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)), I.Small γ ∧
      (∀ τ ∈ rs, I.Weak τ.1 τ.2) ∧ I.Strict ρ.1 ρ.2 := by
  classical
  haveI := S.finite
  haveI := Fintype.ofFinite S.C
  obtain ⟨D, e, he⟩ := exists_first (none : Option S.C)
  refine ⟨D, cellArc S γ e, ⟨fun a i j => ?_, fun a => ?_, fun a i => rfl⟩, fun τ hτ => ⟨fun i j => ?_, fun i => ?_⟩,
    fun i j => ?_, fun i => Or.inr ⟨?_, ?_⟩⟩
  · show arcCell S γ a (e i) (e j) = ⊥ ∨ arcCell S γ a (e i) (e j) = 0 ∨ arcCell S γ a (e i) (e j) = γ
    cases e i with
    | none =>
      cases e j with
      | none => exact Or.inr (Or.inl rfl)
      | some d =>
        by_cases h : a = 2 ∧ d = S.start
        · exact Or.inr (Or.inl (if_pos h))
        · exact Or.inl (if_neg h)
    | some c =>
      cases e j with
      | none =>
        by_cases h : a = 5 ∧ S.good c
        · exact Or.inr (Or.inr (if_pos h))
        · exact Or.inl (if_neg h)
      | some d =>
        by_cases h : (a ≠ 2 ∧ a ≠ 5 ∧ a ≠ 6) ∧ S.mv a c = some d
        · exact Or.inr (Or.inl (if_pos h))
        · exact Or.inl (if_neg h)
  · show arcCell S γ a (e 0) (e 0) = 0
    rw [he]
    rfl
  · rw [cellArc_wmat, cellArc_wmat, actV_same S (hrs τ hτ)]
  · rw [cellArc_wconst, cellArc_wconst]
  · obtain ⟨u, hu, rfl, hat⟩ := hρ
    rw [cellArc_wmat, cellArc_wmat]
    obtain ⟨⟨h1, h2⟩, h3⟩ := actV_sep S (z := (⊥ : WithBot Γ)) (add := (· ⊔ ·)) (σ := id)
      (θ := fun x => (γ : WithBot Γ) + x) rfl hu hat (fun o => if o = e j then 0 else ⊥)
    cases hi : e i with
    | some c => exact Or.inr ⟨h3 _ c, h3 _ c⟩
    | none =>
      dsimp only
      rw [h1, h2, Function.iterate_id, Function.iterate_id]
      show ((if none = e j then (0 : WithBot Γ) else ⊥) ⊔ ⊥ < (if none = e j then (0 : WithBot Γ) else ⊥) ⊔
          ((γ : WithBot Γ) + if none = e j then (0 : WithBot Γ) else ⊥)) ∨
        ((if none = e j then (0 : WithBot Γ) else ⊥) ⊔ ((γ : WithBot Γ) + if none = e j then (0 : WithBot Γ) else ⊥) = ⊥ ∧
          (if none = e j then (0 : WithBot Γ) else ⊥) ⊔ ⊥ = ⊥)
      by_cases hj : none = e j
      · left
        rw [if_pos hj, sup_bot_eq, add_zero]
        exact lt_of_lt_of_le (WithBot.coe_lt_coe.2 hγ) le_sup_right
      · right
        rw [if_neg hj, WithBot.add_bot, sup_bot_eq]
        exact ⟨rfl, rfl⟩
  · rw [cellArc_wconst]
    rfl
  · rw [cellArc_wconst]
    rfl

end Cells

/-! ## The first columns as vectors -/

section Positive

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {D : ℕ}

/-- The interpretation with the same matrices and with the first column of each matrix as the vector. -/
def firstCol (I : ArcticInterpretation Γ (D + 1)) : ArcticInterpretation Γ (D + 1) where
  mat := I.mat
  const := fun a i => I.mat a i 0

omit [IsOrderedAddMonoid Γ] in
theorem firstCol_wmat (I : ArcticInterpretation Γ (D + 1)) (w : List ℕ) : (firstCol I).wmat w = I.wmat w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show amul (I.mat a) ((firstCol I).wmat w) = amul (I.mat a) (I.wmat w)
    rw [ih]

theorem first_corner_word {I : ArcticInterpretation Γ (D + 1)} (h : ∀ a, 0 ≤ I.mat a 0 0) (w : List ℕ) :
    0 ≤ I.wmat w 0 0 := by
  induction w with
  | nil => exact (aone_self (Γ := Γ) (0 : Fin (D + 1))).ge
  | cons a w ih => exact (add_nonneg (h a) ih).trans (le_amul (I.mat a) (I.wmat w) 0 0 0)

/-- The vector of a nonempty word is the first column of its matrix. -/
theorem firstCol_wconst {I : ArcticInterpretation Γ (D + 1)} (h : ∀ a, 0 ≤ I.mat a 0 0) {w : List ℕ} (hw : w ≠ [])
    (i : Fin (D + 1)) : (firstCol I).wconst w i = I.wmat w i 0 := by
  induction w generalizing i with
  | nil => exact absurd rfl hw
  | cons a w ih =>
    show (avec (I.mat a) ((firstCol I).wconst w) i) ⊔ I.mat a i 0 = amul (I.mat a) (I.wmat w) i 0
    by_cases h0 : w = []
    · subst h0
      show (avec (I.mat a) ⊥ i) ⊔ I.mat a i 0 = amul (I.mat a) aone i 0
      rw [avec_bot, mul_aone]
      exact bot_sup_eq _
    · rw [show (firstCol I).wconst w = fun k => I.wmat w k 0 from funext (ih h0)]
      refine sup_eq_left.2 ?_
      calc I.mat a i 0 = I.mat a i 0 + 0 := (add_zero _).symm
        _ ≤ I.mat a i 0 + I.wmat w 0 0 := add_le_add_left (first_corner_word h w) _
        _ ≤ _ := le_amul (I.mat a) (I.wmat w) i 0 0

/-- Positive vectors. A small interpretation gives an interpretation with vectors that are zero in the first
entry. It orients the same rules with nonempty sides. -/
theorem smallPos_of_small {γ : Γ} {rs : List (List ℕ × List ℕ)} (hrs : ∀ τ ∈ rs, τ.1 ≠ [] ∧ τ.2 ≠ [])
    {ρ : List ℕ × List ℕ} (h1 : ρ.1 ≠ []) (h2 : ρ.2 ≠ []) {I : ArcticInterpretation Γ (D + 1)} (hI : I.Small γ)
    (hw : ∀ τ ∈ rs, I.Weak τ.1 τ.2) (hs : I.Strict ρ.1 ρ.2) :
    (firstCol I).SmallPos γ ∧ (∀ τ ∈ rs, (firstCol I).Weak τ.1 τ.2) ∧ (firstCol I).Strict ρ.1 ρ.2 := by
  have h0 : ∀ a, 0 ≤ I.mat a 0 0 := fun a => (hI.2.1 a).ge
  refine ⟨⟨hI.1, fun a i => hI.1 a i 0, hI.2.1⟩, fun τ hτ => ⟨fun i j => ?_, fun i => ?_⟩, fun i j => ?_, fun i => ?_⟩
  · rw [firstCol_wmat, firstCol_wmat]
    exact (hw τ hτ).1 i j
  · rw [firstCol_wconst h0 (hrs τ hτ).1, firstCol_wconst h0 (hrs τ hτ).2]
    exact (hw τ hτ).1 i 0
  · rw [firstCol_wmat, firstCol_wmat]
    exact hs.1 i j
  · rw [firstCol_wconst h0 h1, firstCol_wconst h0 h2]
    exact hs.1 i 0

end Positive

/-! ## Conversions -/

section Conversions

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {D : ℕ}

/-- Convertible words have the same matrix and the same vector. -/
theorem arctic_conv {I : ArcticInterpretation Γ D} {rs : List (List ℕ × List ℕ)} (hs : ∀ τ ∈ rs, τ.swap ∈ rs)
    (hw : ∀ τ ∈ rs, I.Weak τ.1 τ.2) {u v : List ℕ} (h : StrConv rs u v) :
    I.wmat u = I.wmat v ∧ I.wconst u = I.wconst v := by
  induction h with
  | rel u v h =>
    obtain ⟨x, y, τ, hτ, rfl, rfl⟩ := h
    have e1 : I.wmat τ.1 = I.wmat τ.2 := by
      ext i j
      exact le_antisymm ((hw _ (hs τ hτ)).1 i j) ((hw τ hτ).1 i j)
    have e2 : I.wconst τ.1 = I.wconst τ.2 :=
      funext fun i => le_antisymm ((hw _ (hs τ hτ)).2 i) ((hw τ hτ).2 i)
    constructor
    · rw [wmat_append, wmat_append, wmat_append, wmat_append, e1]
    · rw [wconst_append, wconst_append, wconst_append, wconst_append, e1, e2]
  | refl u => exact ⟨rfl, rfl⟩
  | symm u v _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans u v t _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩

omit [IsOrderedAddMonoid Γ] in
theorem arctic_eval_append (I : ArcticInterpretation Γ D) (u v : List ℕ) (x : Fin D → WithBot Γ) :
    I.eval (u ++ v) x = I.eval u (I.eval v x) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    show avec (I.mat a) (I.eval (u ++ v) x) ⊔ I.const a = avec (I.mat a) (I.eval u (I.eval v x)) ⊔ I.const a
    rw [ih]

/-- The functions map the vectors with first coordinate at least zero to such vectors. -/
def KeepsFirst (I : ArcticInterpretation Γ (D + 1)) : Prop := ∀ a, 0 ≤ I.mat a 0 0 ∨ 0 ≤ I.const a 0

theorem KeepsFirst.word {I : ArcticInterpretation Γ (D + 1)} (h : KeepsFirst I) {x : Fin (D + 1) → WithBot Γ}
    (hx : 0 ≤ x 0) (w : List ℕ) : 0 ≤ I.eval w x 0 := by
  induction w with
  | nil => exact hx
  | cons a w ih =>
    show 0 ≤ (avec (I.mat a) (I.eval w x) 0) ⊔ I.const a 0
    rcases h a with h1 | h1
    · exact ((add_nonneg h1 ih).trans (le_avec (I.mat a) (I.eval w x) 0 0)).trans le_sup_left
    · exact h1.trans le_sup_right

/-- Convertible words have the same values at the vectors with first coordinate at least zero. -/
theorem arctic_conv_val {I : ArcticInterpretation Γ (D + 1)} (hk : KeepsFirst I) {rs : List (List ℕ × List ℕ)}
    (hs : ∀ τ ∈ rs, τ.swap ∈ rs) (hw : ∀ τ ∈ rs, I.WeakVal τ.1 τ.2) {u v : List ℕ} (h : StrConv rs u v)
    {x : Fin (D + 1) → WithBot Γ} (hx : 0 ≤ x 0) : I.eval u x = I.eval v x := by
  induction h with
  | rel u v h =>
    obtain ⟨a, b, τ, hτ, rfl, rfl⟩ := h
    have e1 : I.eval τ.1 (I.eval b x) = I.eval τ.2 (I.eval b x) := funext fun i =>
      le_antisymm (hw _ (hs τ hτ) _ (hk.word hx b) i) (hw τ hτ _ (hk.word hx b) i)
    rw [arctic_eval_append, arctic_eval_append, arctic_eval_append, arctic_eval_append, e1]
  | refl u => rfl
  | symm u v _ ih => exact ih.symm
  | trans u v t _ _ ih1 ih2 => exact ih1.trans ih2

end Conversions

/-! ## Rules in contexts -/

section Contexts

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {D : ℕ}

/-- The strict order of vectors. Each entry is greater, or both entries are `⊥`. -/
def StrictAbove (x y : Fin D → WithBot Γ) : Prop := ∀ i, y i < x i ∨ (x i = ⊥ ∧ y i = ⊥)

/-- Each letter maps the vectors with first coordinate at least zero to such vectors and keeps the strict order of
these vectors. With such an interpretation the strict orientation of a rule holds in every context. -/
def KeepsStrict (I : ArcticInterpretation Γ (D + 1)) : Prop :=
  KeepsFirst I ∧ ∀ (a : ℕ) (x y : Fin (D + 1) → WithBot Γ), 0 ≤ x 0 → 0 ≤ y 0 → StrictAbove x y →
    StrictAbove (I.eval [a] x) (I.eval [a] y)

theorem strictAbove_avec (M : ArcMat Γ D) {x y : Fin D → WithBot Γ} (h : StrictAbove x y) :
    StrictAbove (avec M x) (avec M y) := by
  intro i
  by_cases hb : avec M y i = ⊥
  · by_cases ht : avec M x i = ⊥
    · exact Or.inr ⟨ht, hb⟩
    · left
      rw [hb]
      exact bot_lt_iff_ne_bot.2 ht
  · left
    obtain ⟨k, hk⟩ := exists_avec M y i
    rw [hk] at hb ⊢
    have hne : M i k ≠ ⊥ := fun he => hb (by rw [he, WithBot.bot_add])
    rcases h k with hlt | ⟨_, he⟩
    · exact (WithBot.add_lt_add_left hne hlt).trans_le (le_avec M x i k)
    · exact absurd (by rw [he, WithBot.add_bot]) hb

/-- Contexts. A small interpretation keeps the strict order. -/
theorem keepsStrict_of_small {γ : Γ} {I : ArcticInterpretation Γ (D + 1)} (h : I.Small γ) : KeepsStrict I := by
  have e : ∀ (a : ℕ) (x : Fin (D + 1) → WithBot Γ), I.eval [a] x = avec (I.mat a) x := fun a x => by
    show avec (I.mat a) x ⊔ I.const a = _
    rw [show I.const a = ⊥ from funext (h.2.2 a)]
    exact sup_bot_eq _
  refine ⟨fun a => Or.inl (h.2.1 a).ge, fun a x y _ _ hxy => ?_⟩
  rw [e, e]
  exact strictAbove_avec _ hxy

theorem KeepsStrict.word {I : ArcticInterpretation Γ (D + 1)} (h : KeepsStrict I) {x y : Fin (D + 1) → WithBot Γ}
    (hx : 0 ≤ x 0) (hy : 0 ≤ y 0) (hxy : StrictAbove x y) (w : List ℕ) :
    StrictAbove (I.eval w x) (I.eval w y) := by
  induction w with
  | nil => exact hxy
  | cons a w ih => exact h.2 a _ _ (h.1.word hx w) (h.1.word hy w) ih

theorem arctic_eval_mono (I : ArcticInterpretation Γ D) (w : List ℕ) {x y : Fin D → WithBot Γ}
    (h : ∀ i, x i ≤ y i) (i : Fin D) : I.eval w x i ≤ I.eval w y i := by
  induction w generalizing i with
  | nil => exact h i
  | cons a w ih =>
    show avec (I.mat a) (I.eval w x) i ⊔ I.const a i ≤ avec (I.mat a) (I.eval w y) i ⊔ I.const a i
    exact sup_le_sup_right (avec_mono (fun _ _ => le_rfl) ih i) _

/-- The removal. With integer entries, an interpretation that keeps the strict order proves termination of
the strictly oriented rule relative to the weakly oriented rules. -/
theorem relTerminates_of_keepsStrict {I : ArcticInterpretation ℤ (D + 1)} (hI : KeepsStrict I)
    {rs : List (List ℕ × List ℕ)} (hw : ∀ τ ∈ rs, I.WeakVal τ.1 τ.2) {ρ : List ℕ × List ℕ}
    (hs : I.StrictVal ρ.1 ρ.2) : RelTerminates rs ρ := by
  let z : Fin (D + 1) → WithBot ℤ := fun _ => 0
  have h0 : 0 ≤ z 0 := le_rfl
  -- the weak rules do not raise the value
  have h1 : ∀ {u u' : List ℕ}, Relation.ReflTransGen (StrStep rs) u u' → I.eval u' z 0 ≤ I.eval u z 0 := by
    intro u u' h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih =>
      refine le_trans ?_ ih
      obtain ⟨x, y, τ, hτ, rfl, rfl⟩ := h
      rw [arctic_eval_append, arctic_eval_append, arctic_eval_append, arctic_eval_append]
      exact arctic_eval_mono I x (hw τ hτ _ (hI.1.word h0 y)) 0
  -- the rule lowers the value
  have h2 : ∀ {u u' : List ℕ}, StrStep [ρ] u u' → I.eval u' z 0 < I.eval u z 0 := by
    rintro u u' ⟨x, y, τ, hτ, rfl, rfl⟩
    rw [List.mem_singleton.1 hτ]
    rw [arctic_eval_append, arctic_eval_append, arctic_eval_append, arctic_eval_append]
    have h3 := hI.1.word h0 y
    rcases hI.word (hI.1.word h3 ρ.1) (hI.1.word h3 ρ.2) (hs _ h3) x 0 with h4 | ⟨h4, _⟩
    · exact h4
    · exact absurd h4 (ne_bot_of_le_ne_bot (WithBot.coe_ne_bot (a := (0 : ℤ)))
        (hI.1.word (hI.1.word h3 ρ.1) x))
  -- the value is a natural number
  have h3 : ∀ w, ∃ n : ℕ, I.eval w z 0 = ((n : ℤ) : WithBot ℤ) := fun w => by
    have h4 := hI.1.word h0 w
    cases h5 : I.eval w z 0 with
    | bot =>
      rw [h5] at h4
      exact absurd (le_bot_iff.1 h4) (WithBot.coe_ne_bot (a := (0 : ℤ)))
    | coe k =>
      rw [h5, ← WithBot.coe_zero, WithBot.coe_le_coe] at h4
      exact ⟨k.toNat, by rw [Int.toNat_of_nonneg h4]⟩
  choose n hn using h3
  refine Subrelation.wf (r := InvImage (· < ·) n) ?_ (InvImage.wf n wellFounded_lt)
  rintro a b ⟨u, u', k1, k2, k3⟩
  have h4 := (h1 k3).trans_lt ((h2 k2).trans_le (h1 k1))
  rw [hn, hn, WithBot.coe_lt_coe, Nat.cast_lt] at h4
  exact h4

end Contexts

/-! ## The theorems -/

section Theorems

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- One fixed system. There is one finite system `rs`, closed under the exchange of the sides and with
nonempty sides, with the following property. Let `X` be a property of rules that holds if both kinds of small arctic
interpretations orient the rules of `rs` weakly and the rule strictly. Let `X` exclude a conversion of the two sides
of the rule. No computable function gives the right answer for `X` on every rule with nonempty sides of the same
length. -/
theorem exists_arctic_system {γ : Γ} (hγ : 0 < γ) : ∃ rs : List (List ℕ × List ℕ),
    (∀ ρ ∈ rs, ρ.1 ≠ [] ∧ ρ.2 ≠ [] ∧ ρ.swap ∈ rs) ∧
      ∀ X : List ℕ × List ℕ → Prop,
        (∀ ρ, (∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)), I.Small γ ∧
            (∀ τ ∈ rs, I.Weak τ.1 τ.2) ∧ I.Strict ρ.1 ρ.2) →
          (∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)), I.SmallPos γ ∧
            (∀ τ ∈ rs, I.Weak τ.1 τ.2) ∧ I.Strict ρ.1 ρ.2) → X ρ) →
        (∀ ρ, X ρ → ¬ StrConv rs ρ.1 ρ.2) →
          ¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧
            ∀ ρ, ρ.1 ≠ [] → ρ.1.length = ρ.2.length → (f ρ = true ↔ X ρ) := by
  obtain ⟨rs, pr, _, h1, h2, h3, _, h4⟩ := exists_separating_system
  refine ⟨rs, h1, fun X hlow hup => ?_⟩
  rintro ⟨f, hf, h⟩
  refine h4 ⟨fun n => !f (pr n), Primrec.not.to_comp.comp (hf.comp h2.to_comp), fun n => ⟨?_, fun h5 => ?_⟩⟩
  · rintro ⟨S, hS, hsep⟩
    obtain ⟨D, I, a1, a2, a3⟩ := arctic_of_cells S hS hsep hγ
    have hne : (pr n).2 ≠ [] := fun h0 => by
      have h5 := (h3 n).2
      rw [h0, List.length_nil] at h5
      exact (h3 n).1 (List.length_eq_zero_iff.1 h5)
    have h5 : f (pr n) = true := (h _ (h3 n).1 (h3 n).2).2 (hlow _ ⟨D, I, a1, a2, a3⟩
      ⟨D, firstCol I, smallPos_of_small (fun τ hτ => ⟨(h1 τ hτ).1, (h1 τ hτ).2.1⟩) (h3 n).1 hne a1 a2 a3⟩)
    show (!f (pr n)) = false
    rw [h5]
    rfl
  · have h6 : f (pr n) = false := Bool.eq_false_iff.2 fun h6 => hup _ ((h _ (h3 n).1 (h3 n).2).1 h6) h5
    show (!f (pr n)) = true
    rw [h6]
    rfl

/-- Classes of interpretations. Let `P` be a class of arctic interpretations with finite first values that
contains all small interpretations of one of the two kinds. No algorithm decides if an interpretation in `P` orients
the weak rules weakly and the other rule strictly. -/
theorem no_algorithm_arctic_class {γ : Γ} (hγ : 0 < γ) {P : ∀ D : ℕ, ArcticInterpretation Γ (D + 1) → Prop}
    (hP : (∀ D I, I.Small γ → P D I) ∨ ∀ D I, I.SmallPos γ → P D I)
    (hfin : ∀ D I, P D I → I.SomewhereFinite) :
    ¬ ∃ f : List (List ℕ × List ℕ) × (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ c, NonemptyLeft c → (f c = true ↔ ∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)), P D I ∧
        (∀ ρ ∈ c.1, I.Weak ρ.1 ρ.2) ∧ I.Strict c.2.1 c.2.2) := by
  rintro ⟨f, hf, h⟩
  obtain ⟨rs, h1, h2⟩ := exists_arctic_system hγ
  refine h2 (fun ρ => ∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)), P D I ∧
    (∀ τ ∈ rs, I.Weak τ.1 τ.2) ∧ I.Strict ρ.1 ρ.2) (fun ρ a b => ?_) (fun ρ hX hc => ?_)
    ⟨fun ρ => f (rs, ρ), hf.comp (Computable.pair (Computable.const rs) Computable.id),
      fun ρ hρ _ => h (rs, ρ) ⟨fun τ hτ => (h1 τ hτ).1, hρ⟩⟩
  · rcases hP with hP | hP
    · obtain ⟨D, I, hs, h⟩ := a
      exact ⟨D, I, hP D I hs, h⟩
    · obtain ⟨D, I, hs, h⟩ := b
      exact ⟨D, I, hP D I hs, h⟩
  · obtain ⟨D, I, hI, hw, hs⟩ := hX
    obtain ⟨e1, e2⟩ := arctic_conv (fun τ hτ => (h1 τ hτ).2.2) hw hc
    refine Strict.not_weak (hfin D I hI) hs ⟨fun i j => ?_, fun i => ?_⟩
    · rw [e1]
    · rw [e2]

/-- Values. The same if the rules are oriented by the values at all vectors with first coordinate at least
zero, for interpretations that map these vectors to such vectors. -/
theorem no_algorithm_arctic_values {γ : Γ} (hγ : 0 < γ) {P : ∀ D : ℕ, ArcticInterpretation Γ (D + 1) → Prop}
    (hP : (∀ D I, I.Small γ → P D I) ∨ ∀ D I, I.SmallPos γ → P D I)
    (hkeep : ∀ D I, P D I → KeepsFirst I) :
    ¬ ∃ f : List (List ℕ × List ℕ) × (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ c, NonemptyLeft c → (f c = true ↔ ∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)), P D I ∧
        (∀ ρ ∈ c.1, I.WeakVal ρ.1 ρ.2) ∧ I.StrictVal c.2.1 c.2.2) := by
  rintro ⟨f, hf, h⟩
  obtain ⟨rs, h1, h2⟩ := exists_arctic_system hγ
  have hfin : ∀ D I, P D I → I.SomewhereFinite := fun D I hI a => (hkeep D I hI a).imp
    (fun h => ne_bot_of_le_ne_bot (WithBot.coe_ne_bot (a := (0 : Γ))) h)
    fun h => ne_bot_of_le_ne_bot (WithBot.coe_ne_bot (a := (0 : Γ))) h
  refine h2 (fun ρ => ∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)), P D I ∧
    (∀ τ ∈ rs, I.WeakVal τ.1 τ.2) ∧ I.StrictVal ρ.1 ρ.2) (fun ρ a b => ?_) (fun ρ hX hc => ?_)
    ⟨fun ρ => f (rs, ρ), hf.comp (Computable.pair (Computable.const rs) Computable.id),
      fun ρ hρ _ => h (rs, ρ) ⟨fun τ hτ => (h1 τ hτ).1, hρ⟩⟩
  · rcases hP with hP | hP
    · obtain ⟨D, I, hs, hw, ht⟩ := a
      exact ⟨D, I, hP D I hs, fun ρ hρ => Weak.weakVal I (hw ρ hρ), Strict.strictVal I ht⟩
    · obtain ⟨D, I, hs, hw, ht⟩ := b
      exact ⟨D, I, hP D I hs, fun ρ hρ => Weak.weakVal I (hw ρ hρ), Strict.strictVal I ht⟩
  · obtain ⟨D, I, hI, hw, hs⟩ := hX
    obtain ⟨x, hx, i, hi⟩ := StrictVal.exists_lt (hfin D I hI) hs
    rw [arctic_conv_val (hkeep D I hI) (fun τ hτ => (h1 τ hτ).2.2) hw hc hx] at hi
    exact lt_irrefl _ hi

/-- Arctic natural numbers. The entries are natural numbers and `⊥`, and each letter has a finite first
entry of the matrix or of the vector. -/
theorem no_algorithm_arctic_naturals :
    ¬ ∃ f : List (List ℕ × List ℕ) × (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ c, NonemptyLeft c → (f c = true ↔ ∃ (D : ℕ) (I : ArcticInterpretation ℤ (D + 1)),
        ((∀ a i j, I.mat a i j = ⊥ ∨ 0 ≤ I.mat a i j) ∧ (∀ a i, I.const a i = ⊥ ∨ 0 ≤ I.const a i) ∧
          I.SomewhereFinite) ∧ (∀ ρ ∈ c.1, I.Weak ρ.1 ρ.2) ∧ I.Strict c.2.1 c.2.2) := by
  refine no_algorithm_arctic_class (Γ := ℤ) one_pos
    (P := fun D I => (∀ a i j, I.mat a i j = ⊥ ∨ 0 ≤ I.mat a i j) ∧
      (∀ a i, I.const a i = ⊥ ∨ 0 ≤ I.const a i) ∧ I.SomewhereFinite) (Or.inl fun D I hs => ?_)
    fun D I h => h.2.2
  refine ⟨fun a i j => ?_, fun a i => Or.inl (hs.2.2 a i), fun a => Or.inl ?_⟩
  · rcases hs.1 a i j with h | h | h
    · exact Or.inl h
    · exact Or.inr h.ge
    · refine Or.inr ?_
      rw [h, ← WithBot.coe_zero, WithBot.coe_le_coe]
      exact zero_le_one
  · rw [hs.2.1 a]
    exact WithBot.coe_ne_bot (a := (0 : ℤ))

/-- Arctic integers. The entries are integers and `⊥`, and the first entry of each vector is at least
zero. -/
theorem no_algorithm_arctic_integers :
    ¬ ∃ f : List (List ℕ × List ℕ) × (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ c, NonemptyLeft c → (f c = true ↔ ∃ (D : ℕ) (I : ArcticInterpretation ℤ (D + 1)),
        (∀ a, 0 ≤ I.const a 0) ∧ (∀ ρ ∈ c.1, I.Weak ρ.1 ρ.2) ∧ I.Strict c.2.1 c.2.2) :=
  no_algorithm_arctic_class (Γ := ℤ) one_pos (P := fun _ I => ∀ a, 0 ≤ I.const a 0)
    (Or.inr fun _ _ hs a => (hs.2.2 a).ge) fun _ _ h a =>
      Or.inr (ne_bot_of_le_ne_bot (WithBot.coe_ne_bot (a := (0 : ℤ))) (h a))

/-- Removal in contexts. The interpretations keep the strict order of the vectors. No algorithm decides if
such an interpretation of some dimension orients the weak rules weakly and the other rule strictly. -/
theorem no_algorithm_arctic_contexts {γ : Γ} (hγ : 0 < γ) :
    ¬ ∃ f : List (List ℕ × List ℕ) × (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ c, NonemptyLeft c → (f c = true ↔ ∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)), KeepsStrict I ∧
        (∀ ρ ∈ c.1, I.Weak ρ.1 ρ.2) ∧ I.Strict c.2.1 c.2.2) :=
  no_algorithm_arctic_class hγ (P := fun _ I => KeepsStrict I) (Or.inl fun _ _ h => keepsStrict_of_small h)
    fun _ _ h a => (h.1 a).imp (fun h => ne_bot_of_le_ne_bot (WithBot.coe_ne_bot (a := (0 : Γ))) h)
      fun h => ne_bot_of_le_ne_bot (WithBot.coe_ne_bot (a := (0 : Γ))) h

end Theorems

end ObservationBoundary.Meta.MatrixTermination
