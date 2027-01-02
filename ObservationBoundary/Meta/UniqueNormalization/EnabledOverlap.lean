import ObservationBoundary.Meta.UniqueNormalization.SemiEquationalConfluence
import ObservationBoundary.Meta.UniqueNormalization.Coalgebra

/-! The outer symbol stays fixed. Reductions act on its arguments.
Independent substitutions express the convention of disjoint variables. -/
set_option autoImplicit false
namespace ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap
open ObservationBoundary.Meta.Rewriting

universe u v
variable {σ : Type u} {ν : Type v} {C : CTRS σ ν}
variable {r : CRule σ ν} {p q : Term σ ν}

def Below (E : Term σ ν → Term σ ν → Prop) (x y : Term σ ν) : Prop :=
  ∃ f xs ys, x = Term.app f xs ∧ y = Term.app f ys ∧ List.Forall₂ E xs ys

def Enabled (C : CTRS σ ν) (r : CRule σ ν) (s : Subst σ ν) : Prop :=
  ∀ p ∈ r.conds, cconv C (Subst.apply s p.1) (Subst.apply s p.2)

def Matches (C : CTRS σ ν) (r : CRule σ ν) (q t : Term σ ν) : Prop :=
  ∃ s, t = Subst.apply s q ∧ Enabled C r s

def Separated (C : CTRS σ ν) :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ q, Subterm q a.lhs → q.isApp = true →
    ∀ x y, Matches C a q x → Matches C b b.lhs y →
      Below (cconv C) x y → a = b ∧ q = a.lhs

theorem inherits_linear (h : Subterm q p) (hl : Term.LeftLinear p) : Term.LeftLinear q := by
  induction h with
  | refl => exact hl
  | @arg a f xs ha _ ih =>
    apply ih
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem ha
    unfold Term.LeftLinear at *
    rw [varOccurrences_app_eq, List.flatMap_append, List.flatMap_cons, List.nodup_append] at hl
    exact (List.nodup_append.mp hl.2.1).1

theorem persists_one (ll : CLeftLinear C) (no : NoFeasibleOverlap C (cconv C))
    (hr : r ∈ C) (sub : Subterm q r.lhs) {f xs ys}
    (src : Matches C r q (.app f xs))
    (move : CParList C (cconv C) xs ys) : Matches C r q (.app f ys) ∨ q.isApp = false := by
  cases q with
  | var => exact .inr rfl
  | app g ps =>
    left
    obtain ⟨s,eq,ok⟩ := src
    rw [Subst.apply_app] at eq
    obtain ⟨rfl,rfl⟩ := Term.app.inj eq
    have nd := inherits_linear sub (ll _ hr)
    unfold Term.LeftLinear at nd
    rw [varOccurrences_app_eq] at nd
    have safe : ∀ a ∈ ps, ∀ t, Subterm t a → t.isApp = true →
        ¬ IsOracleRedex C (cconv C) (Subst.apply s t) := by
      intro a ha t ta app hit
      obtain ⟨r',hr',s',same,ok'⟩ := hit
      have inc : Subterm t (.app f ps) := .arg ha ta
      have full := (no _ hr _ hr' t (inc.trans sub) app s s' same ok ok').2
      have hlt : t.size < (Term.app f ps).size := lt_of_le_of_lt ta.size_le (Term.size_lt_of_mem ha)
      apply (Nat.not_lt_of_ge sub.size_le)
      rwa [← full]
    obtain ⟨t,eq,inside,outside⟩ := cparList_pattern_decompose s ps
      (fun p _ => cpar_pattern_decompose s p) nd safe ys move
    have both (x : ν) : CPar C (cconv C) (s x) (t x) := by
      by_cases hit : ∃ a ∈ ps, VarOccurs x a
      · exact inside x hit
      · rw [outside x hit]
        exact CPar.refl _ _ _
    refine ⟨t,by rw [Subst.apply_app,eq],?_⟩
    intro a ha
    exact oracleStable_cconv C _ _ _ _ (ok a ha)
      (CPar.apply_pointwise a.1 (fun x _ => both x))
      (CPar.apply_pointwise a.2 (fun x _ => both x))

def Advance (C : CTRS σ ν) :=
  Relation.ReflTransGen (CParList C (cconv C))

theorem persists (ll : CLeftLinear C) (no : NoFeasibleOverlap C (cconv C))
    (hr : r ∈ C) (sub : Subterm q r.lhs) (app : q.isApp = true) {f xs ys}
    (src : Matches C r q (.app f xs)) (steps : Advance C xs ys) :
    Matches C r q (.app f ys) := by
  induction steps with
  | refl => exact src
  | tail _ h ih =>
    exact (persists_one ll no hr sub ih h).resolve_right (fun nv => by rw [app] at nv; cases nv)

theorem advance_cons {x y : Term σ ν} {xs ys : List (Term σ ν)}
    (a : CStepStar C x y) (b : Advance C xs ys) : Advance C (x::xs) (y::ys) := by
  have first : Advance C (x::xs) (y::xs) := by
    induction a with
    | refl => exact .refl
    | tail _ e ih =>
      exact .tail ih (.cons (CPar.of_cstepE (cstepE_cconv_of_cstep e)) (CParList.refl _ _ _))
  apply first.trans
  induction b with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (.cons (CPar.refl _ _ _) e)

theorem advance_join (h : cconfluent C) {xs ys} (conv : List.Forall₂ (cconv C) xs ys) :
    ∃ zs, Advance C xs zs ∧ Advance C ys zs := by
  induction conv with
  | nil => exact ⟨_,.refl,.refl⟩
  | cons pair _ ih =>
    obtain ⟨z,xz,yz⟩ := relJoinable_of_relConv h pair
    obtain ⟨zs,xs,ys⟩ := ih
    exact ⟨z::zs,advance_cons xz xs,advance_cons yz ys⟩

theorem below_refl (C : CTRS σ ν) (s : Subst σ ν) (app : q.isApp = true) :
    Below (cconv C) (Subst.apply s q) (Subst.apply s q) := by
  cases q with
  | var => cases app
  | app f ps =>
    rw [Subst.apply_app]
    refine ⟨f,_,_,rfl,rfl,?_⟩
    generalize Subst.applyList s ps = xs
    induction xs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (relConv.refl _) ih

theorem separated_iff (ll : CLeftLinear C) (vc : CVarCondition C) :
    Separated C ↔ NoFeasibleOverlap C (cconv C) := by
  constructor
  · intro sep a ha b hb t ta app s w eq ena enb
    exact sep _ ha _ hb _ ta app _ _ ⟨s,rfl,ena⟩ ⟨w,eq,enb⟩ (below_refl C s app)
  · intro no a ha b hb t ta app x y ax by' rel
    obtain ⟨f,xs,ys,rfl,rfl,h⟩ := rel
    obtain ⟨zs,xz,yz⟩ := advance_join (cconfluent_of_noFeasibleOverlap ll vc no) h
    obtain ⟨s,hs,ena⟩ := persists ll no ha ta app ax xz
    obtain ⟨w,hw,enb⟩ := persists ll no hb (.refl _) b.lhs_isApp by' yz
    exact no _ ha _ hb t ta app s w (hs.symm.trans hw) ena enb

end ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap

#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.Below
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.Enabled
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.Matches
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.Separated
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.inherits_linear
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.persists_one
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.Advance
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.persists
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.advance_cons
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.advance_join
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.below_refl
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.separated_iff
