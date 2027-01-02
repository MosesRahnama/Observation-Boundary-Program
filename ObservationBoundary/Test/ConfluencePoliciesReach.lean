import ObservationBoundary.Meta.UniqueNormalization.ConfluencePolicies
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace ObservationBoundary.Test.ConfluencePoliciesReach
open ObservationBoundary.Meta.UniqueNormalization.Normalization
open ObservationBoundary.Meta.UniqueNormalization.Policies

universe u
variable {I : Type u}

example (B F : Policy I → Prop) (hs : ∀ i, B (fun j => j = i)) :
    (∃ (X : Type u) (R : Policy I → X → X → Prop),
      Controlled B R ∧ (∀ P, SN (R P)) ∧ ∀ P, CR (R P) ↔ F P) ↔
    ∀ P, ¬ F P → ∃ S T, B S ∧ B T ∧ Within S P ∧ Within T P ∧
      ∀ Q, Within S Q → Within T Q → Within Q P → ¬ F Q :=
  representation_iff hs

def small (s : Policy (Fin 3)) := ∀ i j, s i → s j → i = j
def proper (s : Policy (Fin 3)) := ¬ ∀ i, s i

theorem no_single_bit : ¬ Represented small proper := by
  have hs : Singletons small := fun _ _ _ h k => h.trans k.symm
  intro rep
  have law := (representation_iff hs).mp rep
  let top : Policy (Fin 3) := fun _ => True
  have only : ∀ s, Within s top → ¬ proper s → s = top := by
    intro s _ h
    have all : ∀ i, s i := Classical.byContradiction h
    exact funext fun i => propext ⟨fun _ => True.intro, fun _ => all i⟩
  obtain ⟨S,T,a,b,cover⟩ := isolated law top (fun h => h (fun _ => True.intro)) only
  have clash (s : Policy (Fin 3)) (hs : small s) (i j : Fin 3) (ne : i ≠ j)
      (si : s i) (sj : s j) := ne (hs i j si sj)
  rcases (cover 0).mp True.intro with l0|r0 <;>
    rcases (cover 1).mp True.intro with l1|r1 <;>
    rcases (cover 2).mp True.intro with l2|r2
  all_goals first
    | exact clash _ a 0 1 (by decide) l0 l1
    | exact clash _ a 1 2 (by decide) l1 l2
    | exact clash _ a 0 2 (by decide) l0 l2
    | exact clash _ b 0 1 (by decide) r0 r1
    | exact clash _ b 1 2 (by decide) r1 r2
    | exact clash _ b 0 2 (by decide) r0 r2

theorem permitted_with_full_support : Represented (fun _ => True) proper := by
  obtain ⟨X,R,w,h,_,_,all⟩ := realize_every_family proper
  exact ⟨X,R,h,fun p => (all p).1, fun p => (all p).2.1⟩

/-- A relation without confluence has three distinct states. -/
theorem three_states {X : Type u} {R : X → X → Prop} (bad : ¬ CR R) :
    ∃ x y z : X, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  unfold CR at bad
  push_neg at bad
  obtain ⟨x, y, z, xy, xz, no⟩ := bad
  refine ⟨x, y, z, ?_, ?_, ?_⟩
  · rintro rfl
    exact no z xz .refl
  · rintro rfl
    exact no y .refl xy
  · rintro rfl
    exact no y .refl .refl

inductive Tri where
  | source | left | right
  deriving DecidableEq, Fintype

/-- The left exit needs permission zero. The right exit needs the other two permissions. -/
def triStep (P : Policy (Fin 3)) (x y : Tri) : Prop :=
  x = .source ∧ ((y = .left ∧ P 0) ∨ (y = .right ∧ P 1 ∧ P 2))

theorem tri_controlled : Controlled (fun _ => True) triStep := by
  constructor
  · rintro P Q sub x y ⟨hx, ⟨hy, h⟩ | ⟨hy, h, k⟩⟩
    · exact ⟨hx, .inl ⟨hy, sub 0 h⟩⟩
    · exact ⟨hx, .inr ⟨hy, sub 1 h, sub 2 k⟩⟩
  · intro P x y h
    exact ⟨P, True.intro, fun _ a => a, h⟩

theorem tri_star {P : Policy (Fin 3)} {x y : Tri} (h : Star (triStep P) x y) :
    x = y ∨ triStep P x y := by
  induction h with
  | refl => exact .inl rfl
  | tail _ last ih =>
    rcases ih with rfl | ⟨_, ⟨hb, _⟩ | ⟨hb, _⟩⟩
    · exact .inr last
    · rw [last.1] at hb; cases hb
    · rw [last.1] at hb; cases hb

def triRank : Tri → Nat
  | .source => 1
  | _ => 0

theorem tri_terminates (P : Policy (Fin 3)) : SN (triStep P) := by
  refine Subrelation.wf (r := InvImage (· < ·) triRank) ?_ (InvImage.wf triRank Nat.lt_wfRel.wf)
  rintro b a ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> exact Nat.zero_lt_one

theorem tri_confluent (P : Policy (Fin 3)) : CR (triStep P) ↔ proper P := by
  constructor
  · intro cr all
    obtain ⟨w, l, r⟩ := cr (.single ⟨rfl, .inl ⟨rfl, all 0⟩⟩ : Star (triStep P) .source .left)
      (.single ⟨rfl, .inr ⟨rfl, all 1, all 2⟩⟩ : Star (triStep P) .source .right)
    rcases tri_star l with rfl | ⟨h, _⟩
    · rcases tri_star r with h | ⟨h, _⟩ <;> cases h
    · cases h
  · intro part x y z xy xz
    rcases tri_star xy with rfl | ⟨rfl, hy⟩
    · exact ⟨z, xz, .refl⟩
    rcases tri_star xz with rfl | ⟨_, hz⟩
    · exact ⟨y, .refl, xy⟩
    rcases hy with ⟨rfl, h0⟩ | ⟨rfl, h1, h2⟩ <;> rcases hz with ⟨rfl, k0⟩ | ⟨rfl, k1, k2⟩
    · exact ⟨_, .refl, .refl⟩
    · exact (part (fun i => by fin_cases i <;> assumption)).elim
    · exact (part (fun i => by fin_cases i <;> assumption)).elim
    · exact ⟨_, .refl, .refl⟩

/-- The proper subsets of three permissions occur on three states, and no smaller carrier has
them. -/
theorem proper_on_three_states :
    (Controlled (fun _ => True) triStep ∧ (∀ P, SN (triStep P)) ∧
      (∀ P, CR (triStep P) ↔ proper P) ∧ Fintype.card Tri = 3) ∧
    ∀ (X : Type u) [Fintype X] (R : Policy (Fin 3) → X → X → Prop),
      (∀ P, CR (R P) ↔ proper P) → 3 ≤ Fintype.card X := by
  classical
  refine ⟨⟨tri_controlled, tri_terminates, tri_confluent, rfl⟩, ?_⟩
  intro X _ R h
  have bad : ¬ CR (R fun _ => True) := fun c => (h _).mp c (fun _ => True.intro)
  obtain ⟨x, y, z, xy, xz, yz⟩ := three_states bad
  have card : ({x, y, z} : Finset X).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [xy, xz]),
      Finset.card_insert_of_notMem (by simp [yz]), Finset.card_singleton]
  exact card ▸ Finset.card_le_univ _

end ObservationBoundary.Test.ConfluencePoliciesReach

#check @ObservationBoundary.Meta.UniqueNormalization.Policies.Policy
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.Within
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.Local
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.local_iff
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.Controlled
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.Rejects
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.rejection_law
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.Interval
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.Point
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.Outside
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.Edge
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.height
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.height_bound
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.edge_unit
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.edge_sn
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.Singletons
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.edge_controlled
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.edge_cr
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.unique_iff
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.Represented
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.representation_iff
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.realize_every_family
#check @ObservationBoundary.Meta.UniqueNormalization.Policies.isolated
#check @ObservationBoundary.Test.ConfluencePoliciesReach.small
#check @ObservationBoundary.Test.ConfluencePoliciesReach.proper
#check @ObservationBoundary.Test.ConfluencePoliciesReach.no_single_bit
#check @ObservationBoundary.Test.ConfluencePoliciesReach.permitted_with_full_support
#check @ObservationBoundary.Test.ConfluencePoliciesReach.proper_on_three_states

#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Policy
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Within
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Local
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.local_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Controlled
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Rejects
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.rejection_law
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Interval
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Point
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Outside
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Edge
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.height
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.height_bound
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.edge_unit
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.edge_sn
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Singletons
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.edge_controlled
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.edge_cr
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.unique_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Represented
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.representation_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.realize_every_family
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.isolated
#print axioms ObservationBoundary.Test.ConfluencePoliciesReach.small
#print axioms ObservationBoundary.Test.ConfluencePoliciesReach.proper
#print axioms ObservationBoundary.Test.ConfluencePoliciesReach.no_single_bit
#print axioms ObservationBoundary.Test.ConfluencePoliciesReach.permitted_with_full_support
