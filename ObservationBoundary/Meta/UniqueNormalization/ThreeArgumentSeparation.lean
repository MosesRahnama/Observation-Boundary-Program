import ObservationBoundary.Meta.UniqueNormalization.ModelInfeasibility
import ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck

set_option autoImplicit false

/-!
# One fixed pair of terms for two nonlinear left sides

The right sides can be of arbitrary depth. The variable condition
enters only in the implication to uniqueness. A separating model
can be infinite. A finite model is sufficient.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap
open ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck

def S (t : T) : T := .app 2 [t]
def F (x y z : T) : T := .app 3 [x,y,z]
def X : T := .var 0
def Z : T := atom 0
def left (a : T) : Rule Nat Nat := ⟨F X X X,a,rfl⟩
def right (b : T) : Rule Nat Nat := ⟨F (S X) (S Z) X,b,rfl⟩
def rules (a b : T) : Rules := [left a,right b]

variable {a b : T}

theorem heads {r : Rule Nat Nat} (hr : r ∈ rules a b) :
    ∃ xs, r.lhs = .app 3 xs := by
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> exact ⟨_,rfl⟩

theorem split_rel {α : Type*} {p : α → α → Prop} {x y : α} {xs ys : List α}
    (h : List.Forall₂ p (x :: xs) (y :: ys)) : p x y ∧ List.Forall₂ p xs ys := by
  cases h with | cons h t => exact ⟨h,t⟩

theorem apart (a b : T) : ¬ OmegaUnifiable (left a).lhs (right b).lhs := by
  rintro ⟨E,h,eq⟩
  change E (.app 3 [.var (.inl 0),.var (.inl 0),.var (.inl 0)])
    (.app 3 [.app 2 [.var (.inr 0)],.app 2 [.app 0 []],.var (.inr 0)]) at eq
  have args := h.args_forall₂ eq
  obtain ⟨p,q⟩ := split_rel args
  obtain ⟨t,q⟩ := split_rel q
  obtain ⟨w,_⟩ := split_rel q
  have ys := h.args_forall₂ (h.trans' (h.symm' p) t)
  obtain ⟨y,_⟩ := split_rel ys
  have no := h.symbol_eq (h.trans' (h.symm' t) (h.trans' w y))
  cases no

theorem sub_shapes {r : Rule Nat Nat} (hr : r ∈ rules a b) {q : T}
    (sub : Subterm q r.lhs) (ap : q.isApp = true) :
    q = r.lhs ∨ q = S X ∨ q = S Z ∨ q = Z := by
  have leaf {t : T} (m : t = X ∨ t = Z) (e : Subterm q t) : q = Z := by
    rcases m with rfl|rfl
    · rw [e.eq_of_var] at ap
      cases ap
    · change Subterm q (.app 0 []) at e
      cases e with
      | refl => rfl
      | arg hh _ => simp at hh
  have part {t : T} (m : t = X ∨ t = Z) (e : Subterm q (S t)) : q = S t ∨ q = Z := by
    unfold S at e
    cases e with
    | refl => exact .inl rfl
    | arg hh sub =>
      obtain rfl := List.mem_singleton.mp hh
      exact .inr (leaf m sub)
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · change Subterm q (.app 3 [X,X,X]) at sub
    cases sub with
    | refl => exact .inl rfl
    | arg h st =>
      simp at h
      subst h
      exact .inr (.inr (.inr (leaf (.inl rfl) st)))
  · change Subterm q (.app 3 [S X,S Z,X]) at sub
    cases sub with
    | refl => exact .inl rfl
    | arg h st =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      right
      rcases h with rfl|rfl|rfl
      · exact (part (.inl rfl) st).imp_right Or.inr
      · exact .inr (part (.inr rfl) st)
      · exact .inr (.inr (leaf (.inl rfl) st))

theorem no_omega (a b : T) : NonOmegaOverlapping (rules a b) := by
  intro r hr s hs q sub ap uni
  obtain ⟨xs,eq⟩ := heads hs
  have e : q = r.lhs := by
    rw [eq] at uni
    rcases sub_shapes hr sub ap with e|rfl|rfl|rfl
    · exact e
    · cases root_eq_of_omegaUnifiable uni
    · cases root_eq_of_omegaUnifiable uni
    · cases root_eq_of_omegaUnifiable uni
  subst q
  refine ⟨?_,rfl⟩
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr hs
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl
  · rfl
  · exact (apart a b uni).elim
  · exact (apart a b uni.symm).elim
  · rfl

theorem cross (p q : Subst Nat Nat)
    (h : Below (conv (rules a b)) (Subst.apply p (left a).lhs) (Subst.apply q (right b).lhs)) :
    conv (rules a b) (S Z) (S (S Z)) := by
  obtain ⟨f,xs,ys,hx,hy,h⟩ := h
  simp only [left,right,F,S,Z,X,atom,Subst.apply_app,Subst.applyList_eq_map,
    List.map_cons,List.map_nil,Subst.apply_var,Term.app.injEq] at hx hy
  obtain ⟨rfl,rfl⟩ := hx
  obtain ⟨_,rfl⟩ := hy
  obtain ⟨u,m⟩ := split_rel h
  obtain ⟨v,m⟩ := split_rel m
  obtain ⟨w,_⟩ := split_rel m
  have e := w.symm.trans v
  exact (v.symm.trans u).trans (conv.args 2 (.cons e .nil))

theorem noE_of_pair (h : ¬ conv (rules a b) (S Z) (S (S Z))) : NoE (rules a b) := by
  intro r hr s hs t sub ap p q e
  obtain ⟨xs,eq⟩ := heads hs
  have m : t = r.lhs := by
    obtain ⟨f,us,vs,hx,hy,_⟩ := e
    rw [eq,Subst.apply_app] at hy
    have k := (Term.app.inj hy).1
    subst f
    rcases sub_shapes hr sub ap with ex|rfl|rfl|rfl
    · exact ex
    · simp [S] at hx
    · simp [S] at hx
    · simp [Z,atom] at hx
  subst t
  refine ⟨?_,rfl⟩
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr hs
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl
  · rfl
  · exact (h (cross p q e)).elim
  · exact (h (cross q p (below_symm e))).elim
  · rfl

theorem normal_app (a b : T) (f : Nat) (xs : List T)
    (head : f ≠ 3) (args : ∀ t ∈ xs, NormalForm (rules a b) t) :
    NormalForm (rules a b) (.app f xs) := by
  intro y st
  rcases Step.app_inv st with ⟨r,hr,s,eq,_⟩|⟨pre,post,u,v,eq,_,step⟩
  · obtain ⟨ts,h⟩ := heads hr
    rw [h,Subst.apply_app] at eq
    exact head (Term.app.inj eq).1
  · exact args u (by rw [eq];simp) v step

theorem normal_S {t} (h : NormalForm (rules a b) t) : NormalForm (rules a b) (S t) :=
  normal_app _ _ _ _ (by decide) (by intro u m; obtain rfl := List.mem_singleton.mp m; exact h)

theorem pair_of_UN (h : UNconv (rules a b)) :
    ¬ conv (rules a b) (S Z) (S (S Z)) := by
  have z : NormalForm (rules a b) Z := normal_app _ _ _ _ (by decide) (by simp)
  intro e
  have neq : S Z ≠ S (S Z) := by simp [S,Z,atom]
  exact neq (h _ _ (normal_S z) (normal_S (normal_S z)) e)

theorem criterion (hv : Legal (rules a b)) :
    UNconv (rules a b) ↔ ¬ conv (rules a b) (S Z) (S (S Z)) :=
  ⟨pair_of_UN,fun sep => (unique_both hv (noE_of_pair sep)).1⟩

theorem overlap_criterion (hv : Legal (rules a b)) :
    NoE (rules a b) ↔ ¬ conv (rules a b) (S Z) (S (S Z)) :=
  ⟨fun h => pair_of_UN (unique_both hv h).1,noE_of_pair⟩

def Separates {M : Type*} (I : SymbolInterp Nat M) (ρ : Nat → M) (a b : T) : Prop :=
  I.RulesHold (rules a b) ∧ I.eval ρ (S Z) ≠ I.eval ρ (S (S Z))

theorem by_model {M : Type*} {I : SymbolInterp Nat M} {ρ : Nat → M}
    (h : Separates I ρ a b) (hv : Legal (rules a b)) : UNconv (rules a b) ∧ UNred (rules a b) := by
  apply unique_both hv
  exact noE_of_pair (fun e => h.2 (SymbolInterp.eval_eq_of_conv h.1 e ρ))

theorem model_iff (hv : Legal (rules a b)) :
    UNconv (rules a b) ↔ ∃ (M : Type) (I : SymbolInterp Nat M) (ρ : Nat → M),
      Separates I ρ a b := by
  constructor
  · intro h
    refine ⟨_,quotientInterp (rules a b),fun x => Quotient.mk (convSetoid _) (.var x),
      quotientInterp_rulesHold _,?_⟩
    rw [quotientInterp_eval_canonical,quotientInterp_eval_canonical]
    exact fun e => pair_of_UN h (Quotient.exact e)
  · rintro ⟨_,_,_,h⟩
    exact (by_model h hv).1

end ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation

#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.S
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.F
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.X
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.Z
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.left
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.right
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.rules
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.heads
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.split_rel
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.apart
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.sub_shapes
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.no_omega
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.cross
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.noE_of_pair
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.normal_app
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.normal_S
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.pair_of_UN
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.criterion
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.overlap_criterion
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.Separates
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.by_model
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.model_iff
