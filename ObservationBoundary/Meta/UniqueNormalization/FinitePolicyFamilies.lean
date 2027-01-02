import ObservationBoundary.Meta.UniqueNormalization.ConfluencePolicies
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

/-! Four points per Boolean request suffice. Components indexed by good
requests have no initial fork. No computation on the supplied family is assumed. -/
set_option autoImplicit false
namespace ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies

open ObservationBoundary.Meta.UniqueNormalization.Normalization
open ObservationBoundary.Meta.UniqueNormalization.Policies

universe u
variable {I : Type u}

abbrev Space (I : Type u) := (I → Bool) × Bool × Bool

def mask (s : I → Bool) : Policy I := fun i => s i = true

def exits (s : I → Bool) (P : Policy I) := ∃ i, P i ∧ ¬ mask s i

inductive Move (F : Policy I → Prop) (P : Policy I) : Space I → Space I → Prop where
  | left (s) : ¬ F (mask s) → Within (mask s) P → Move F P (s,false,false) (s,true,false)
  | right (s) : ¬ F (mask s) → Within (mask s) P → Move F P (s,false,false) (s,false,true)
  | leftEnd (s) : exits s P → Move F P (s,true,false) (s,true,true)
  | rightEnd (s) : exits s P → Move F P (s,false,true) (s,true,true)

def level (x : Space I) : Nat :=
  (if x.2.1 then 0 else 1) + (if x.2.2 then 0 else 1)

theorem level_le (x : Space I) : level x ≤ 2 := by
  rcases x with ⟨s,_|_,_|_⟩ <;> simp [level]

theorem level_step {F : Policy I → Prop} {P x y} (h : Move F P x y) : level x = level y + 1 := by
  cases h <;> rfl

theorem move_sn (F : Policy I → Prop) (P) : SN (Move F P) :=
  Subrelation.wf (fun {_ _} h => Nat.lt_of_succ_le (Nat.le_of_eq (level_step h).symm))
    (measure level).wf

theorem move_controlled (F : Policy I → Prop) : Controlled (fun _ => True) (Move F) := by
  constructor
  · intro P Q pq a b e
    cases e with
    | left s bad h => exact .left s bad (fun i hi => pq _ (h i hi))
    | right s bad h => exact .right s bad (fun i hi => pq _ (h i hi))
    | leftEnd s h =>
      obtain ⟨i,hi,no⟩ := h
      exact .leftEnd s ⟨i,pq i hi,no⟩
    | rightEnd s h =>
      obtain ⟨i,hi,no⟩ := h
      exact .rightEnd s ⟨i,pq i hi,no⟩
  · intro P x y h
    exact ⟨P,True.intro,fun _ hi => hi,h⟩

theorem move_cr (F : Policy I → Prop) (P) : CR (Move F P) ↔ F P := by
  classical
  constructor
  · intro cr
    apply Classical.byContradiction
    intro bad
    let s : I → Bool := fun i => decide (P i)
    have eq : mask s = P := by funext i; simp [mask,s]
    have fail : ¬ F (mask s) := eq.symm ▸ bad
    have sub : Within (mask s) P := by rw [eq]; exact fun _ h => h
    have no : ¬ exits s P := by
      rintro ⟨i,h,k⟩
      exact k (by rwa [eq])
    have l : NF (Move F P) (s,true,false) := by
      intro _ h
      cases h with | leftEnd _ e => exact no e
    have r : NF (Move F P) (s,false,true) := by
      intro _ h
      cases h with | rightEnd _ e => exact no e
    have he := unr_of_unc (unc_of_cr cr) l r (.single (.left s fail sub)) (.single (.right s fail sub))
    cases he
  · intro yes
    have escape (s) (no : ¬ F (mask s)) (le : Within (mask s) P) : exits s P := by
      apply Classical.byContradiction
      intro stay
      have eq : mask s = P := by
        funext i
        exact propext ⟨le i, fun h => Classical.byContradiction fun n => stay ⟨i,h,n⟩⟩
      exact no (eq.symm ▸ yes)
    apply (local_iff (move_sn F P)).mp
    intro x y z a b
    cases a with
    | left s n h =>
      cases b with
      | left => exact ⟨_,.refl,.refl⟩
      | right => exact ⟨_,.single (.leftEnd s (escape s n h)),.single (.rightEnd s (escape s n h))⟩
    | right s n h =>
      cases b with
      | right => exact ⟨_,.refl,.refl⟩
      | left => exact ⟨_,.single (.rightEnd s (escape s n h)),.single (.leftEnd s (escape s n h))⟩
    | leftEnd => cases b; exact ⟨_,.refl,.refl⟩
    | rightEnd => cases b; exact ⟨_,.refl,.refl⟩

theorem space_card (I : Type u) [Fintype I] [DecidableEq I] :
    Fintype.card (Space I) = 4 * 2 ^ Fintype.card I := by
  unfold Space
  rw [Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_bool]
  exact Nat.mul_comm _ 4

theorem finite_realization (F : Policy I → Prop) [Fintype I] [DecidableEq I] :
    Fintype.card (Space I) = 4 * 2 ^ Fintype.card I ∧
    Controlled (fun _ => True) (Move F) ∧ (∀ x : Space I, level x ≤ 2) ∧
    (∀ P x y, Move F P x y → level x = level y + 1) ∧
    ∀ P, SN (Move F P) ∧ (CR (Move F P) ↔ F P) :=
  ⟨space_card I,move_controlled F,level_le,fun _ _ _ h => level_step h,
    fun P => ⟨move_sn F P,move_cr F P⟩⟩

end ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies

#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.Space
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.mask
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.exits
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.Move
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.level
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.level_le
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.level_step
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.move_sn
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.move_controlled
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.move_cr
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.space_card
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.finite_realization
