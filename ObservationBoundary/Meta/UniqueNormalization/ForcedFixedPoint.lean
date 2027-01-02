import ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation

set_option autoImplicit false

/-!
# An exact three-element lower bound for a separating interpretation

For the first rule, substitution at S(0) forces a fixed point of S.
Any separating model therefore has three distinct values. An explicit
table attains the bound and verifies both uniqueness statements.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation

def out : T := S (F X (S Z) X)

variable {M : Type*}

def z (I : SymbolInterp Nat M) := I.op 0 []
def s (I : SymbolInterp Nat M) (a : M) := I.op 2 [a]
def f (I : SymbolInterp Nat M) (a b c : M) := I.op 3 [a,b,c]
def u (I : SymbolInterp Nat M) := s I (z I)
def point (I : SymbolInterp Nat M) := f I (u I) (u I) (u I)

theorem diagonal {I : SymbolInterp Nat M} (h : I.RulesHold (rules out Z)) (x : M) :
    f I x x x = s I (f I x (u I) x) := by
  have a := h (left out) (by simp [rules]) (fun _ => x)
  simpa only [left,out,X,F,S,Z,GroundConstantReduction.atom,SymbolInterp.eval,
    SymbolInterp.evalList,f,u,z,s] using a

theorem curve {I : SymbolInterp Nat M} (h : I.RulesHold (rules out Z)) (x : M) :
    f I (s I x) (u I) x = z I := by
  have a := h (right Z) (by simp [rules]) (fun _ => x)
  simpa only [right,X,F,S,Z,GroundConstantReduction.atom,SymbolInterp.eval,
    SymbolInterp.evalList,f,u,z,s] using a

theorem fixed_point {I : SymbolInterp Nat M} (h : I.RulesHold (rules out Z)) :
    s I (point I) = point I := (diagonal h (u I)).symm

theorem forced {I : SymbolInterp Nat M} (h : I.RulesHold (rules out Z)) :
    f I (point I) (u I) (point I) = z I ∧
    f I (point I) (point I) (point I) = u I := by
  have a := curve h (point I)
  rw [fixed_point h] at a
  exact ⟨a, (diagonal h (point I)).trans (congrArg (s I) a)⟩

theorem distinct {I : SymbolInterp Nat M} {ρ : Nat → M} (h : Separates I ρ out Z) :
    z I ≠ u I ∧ z I ≠ point I ∧ u I ≠ point I := by
  have neq : u I ≠ s I (u I) := by
    simpa only [u,z,s,S,Z,GroundConstantReduction.atom,SymbolInterp.eval,SymbolInterp.evalList]
      using h.2
  have zu : z I ≠ u I := fun e => neq (congrArg (s I) e)
  have up : u I ≠ point I := by
    intro e
    apply neq
    rw [e,fixed_point h.1]
  have zp : z I ≠ point I := by
    intro e
    apply up
    unfold u
    rw [e,fixed_point h.1]
  exact ⟨zu,zp,up⟩

theorem lower [Fintype M] {I : SymbolInterp Nat M} {ρ : Nat → M} (h : Separates I ρ out Z) :
    3 ≤ Fintype.card M := by
  classical
  obtain ⟨a,b,c⟩ := distinct h
  have eq : ({z I,u I,point I} : Finset M).card = 3 := by simp [a,b,c]
  rw [← eq]
  exact Finset.card_le_univ _

def next (x : Fin 3) : Fin 3 := if x = 0 then 1 else if x = 1 then 0 else 2
def table (a b c : Fin 3) : Fin 3 :=
  if (a,b,c) = (1,1,1) then 2 else
  if (a,b,c) ∈ [(0,0,0),(2,2,2)] then 1 else 0

def model : SymbolInterp Nat (Fin 3) where
  op
    | 2,[x] => next x
    | 3,[a,b,c] => table a b c
    | _,_ => 0

theorem all_inputs :
    ∀ x : Fin 3, table x x x = next (table x (next 0) x) ∧
      table (next x) (next 0) x = 0 := by decide

theorem model_valid : model.RulesHold (rules out Z) := by
  intro r hr ρ
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · simp only [left,out,X,F,S,Z,GroundConstantReduction.atom,SymbolInterp.eval,SymbolInterp.evalList]
    exact (all_inputs (ρ 0)).1
  · simp only [right,X,F,S,Z,GroundConstantReduction.atom,SymbolInterp.eval,SymbolInterp.evalList]
    exact (all_inputs (ρ 0)).2

theorem separates : Separates model (fun _ => 0) out Z := by
  refine ⟨model_valid,?_⟩
  simp only [S,Z,GroundConstantReduction.atom,SymbolInterp.eval,SymbolInterp.evalList]
  exact (by decide : next 0 ≠ next (next 0))

theorem legal : Legal (rules out Z) := by
  rw [← legal_iff]
  simp [legalB,rules,left,right,out,F,S,Z,X,GroundConstantReduction.atom,Term.varOccurrences]

theorem result : NonOmegaOverlapping (rules out Z) ∧
    UNconv (rules out Z) ∧ UNred (rules out Z) :=
  ⟨no_omega _ _,by_model separates legal⟩

/-- Existence of a model respecting a prescribed zero and unary operation. -/
def Admits (o : M) (g : M → M) : Prop :=
  ∃ I : SymbolInterp Nat M, z I = o ∧ s I = g ∧ Separates I (fun _ => o) out Z

def fill [DecidableEq M] (o : M) (g : M → M) (w x y v : M) : M :=
  if x = y ∧ y = v then (if x = g o then w else g o) else o

def completeTable [DecidableEq M] (o : M) (g : M → M) (w : M) :
    SymbolInterp Nat M where
  op
    | 2,[x] => g x
    | 3,[x,y,v] => fill o g w x y v
    | _,_ => o

theorem fill_diagonal [DecidableEq M] {o w : M} {g : M → M}
    (hw : g w = w) (x : M) :
    fill o g w x x x = g (fill o g w x (g o) x) := by
  by_cases eq : x = g o
  · subst x; simp [fill,hw]
  · simp [fill,eq]

theorem fill_curve [DecidableEq M] {o : M} {g : M → M}
    (apart : g o ≠ g (g o)) (w y : M) : fill o g w (g y) (g o) y = o := by
  have ne : ¬ (g y = g o ∧ g o = y) := by
    rintro ⟨a,b⟩
    subst y
    exact apart a.symm
  simp [fill,ne]

theorem admits_iff (o : M) (g : M → M) :
    Admits o g ↔ g o ≠ g (g o) ∧ ∃ w, g w = w := by
  classical
  constructor
  · rintro ⟨I,rfl,rfl,h⟩
    refine ⟨?_,point I,fixed_point h.1⟩
    simpa only [z,s,S,Z,GroundConstantReduction.atom,SymbolInterp.eval,SymbolInterp.evalList]
      using h.2
  · rintro ⟨ne,w,hw⟩
    refine ⟨completeTable o g w,rfl,rfl,?_,?_⟩
    · intro r hr ρ
      simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl
      · simp only [left,out,X,F,S,Z,GroundConstantReduction.atom,SymbolInterp.eval,SymbolInterp.evalList]
        exact fill_diagonal (o := o) hw (ρ 0)
      · simp only [right,X,F,S,Z,GroundConstantReduction.atom,SymbolInterp.eval,SymbolInterp.evalList]
        exact fill_curve ne w (ρ 0)
    · simp only [S,Z,GroundConstantReduction.atom,SymbolInterp.eval,SymbolInterp.evalList]
      exact ne

end ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint

#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.out
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.z
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.s
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.f
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.u
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.point
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.diagonal
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.curve
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.fixed_point
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.forced
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.distinct
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.lower
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.next
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.table
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.model
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.all_inputs
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.model_valid
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.separates
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.legal
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.result
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.Admits
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.fill
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.completeTable
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.fill_diagonal
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.fill_curve
#print axioms ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.admits_iff
