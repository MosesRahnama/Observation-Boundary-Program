import ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint

set_option autoImplicit false

/-!
# A finite term that excludes every involution

The literal one is a separate symbol. The normalised expression requires
its interpretation to agree with S(0). The expanded expression has no
such premise. Neither conclusion places a size restriction on the carrier.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation
open ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint (z s f u)

def expr (t : T) : T := S (F (F (S X) t X) X (S (F Z t t)))
def full : T := expr (S Z)
def short : T := expr (GroundConstantReduction.atom 1)

variable {M : Type*}

/-- Only two instances of the second equation are needed. -/
theorem obstruction {o : M} {p : M → M} {d : M → M → M → M}
    (inv : Function.Involutive p) (diag : ∀ x, d x x x = o)
    (law : ∀ y, d (p y) (p o) y =
      p (d (d (p y) (p o) y) y (p (d o (p o) (p o))))) : p o = p (p o) := by
  let G := fun y => d (p y) (p o) y
  let v := d o (p o) (p o)
  have atU : G (p o) = v := by simp only [G, v, inv o]
  have eq : ∀ y, G y = p (d (G y) y (p v)) := law
  have r := eq (p o)
  rw [atU] at r
  have fixed : G (p v) = p v := by
    unfold G
    rw [inv v]
    exact (inv _).symm.trans (congrArg p r.symm)
  have a := eq (p v)
  rw [fixed, diag] at a
  rw [a] at fixed
  have b : v = p o := atU.symm.trans fixed
  rw [b] at a
  exact a.symm

theorem excludes {I : SymbolInterp Nat M} {ρ : Nat → M} {t : T}
    (ht : ∀ x, I.eval (fun _ => x) t = u I)
    (h : Separates I ρ Z (expr t)) : ¬ Function.Involutive (s I) := by
  intro inv
  have diag (x : M) : f I x x x = z I := by
    have e := h.1 (left Z) (by simp [rules]) (fun _ => x)
    simpa only [left,X,Z,F,GroundConstantReduction.atom,SymbolInterp.eval,
      SymbolInterp.evalList,f,z] using e
  have law (y : M) : f I (s I y) (u I) y =
      s I (f I (f I (s I y) (u I) y) y (s I (f I (z I) (u I) (u I)))) := by
    have e := h.1 (right (expr t)) (by simp [rules]) (fun _ => y)
    simp only [right,expr,S,F,X,Z,GroundConstantReduction.atom,SymbolInterp.eval,
      SymbolInterp.evalList,ht y] at e
    exact e
  have eq := obstruction inv diag law
  apply h.2
  simpa only [s,z,S,Z,GroundConstantReduction.atom,SymbolInterp.eval,SymbolInterp.evalList] using eq

theorem full_excludes {I : SymbolInterp Nat M} {ρ : Nat → M} (h : Separates I ρ Z full) :
    ¬ Function.Involutive (s I) :=
  excludes (t := S Z) (by intro x; rfl) h

theorem short_excludes {I : SymbolInterp Nat M} {ρ : Nat → M} (one : I.op 1 [] = u I)
    (h : Separates I ρ Z short) : ¬ Function.Involutive (s I) :=
  excludes (t := GroundConstantReduction.atom 1) (by intro x; exact one) h

theorem lower {I : SymbolInterp Nat M} {ρ : Nat → M} [Fintype M]
    (h : Separates I ρ Z full) : 3 ≤ Fintype.card M := by
  classical
  have ne : u I ≠ s I (u I) := by
    simpa only [s,z,u,S,Z,GroundConstantReduction.atom,SymbolInterp.eval,
      SymbolInterp.evalList] using h.2
  have hzu : z I ≠ u I := fun e => ne (congrArg (s I) e)
  by_contra! bad
  have cover (x : M) : x = z I ∨ x = u I := by
    by_contra! hx
    have hc : ({x,z I,u I} : Finset M).card = 3 := by simp [hx.1,hx.2,hzu]
    apply (not_le.mpr bad)
    rw [← hc]
    exact Finset.card_le_univ _
  have back := (cover (s I (u I))).resolve_right ne.symm
  apply full_excludes h
  intro x
  rcases cover x with rfl|rfl
  · exact back
  · rw [back]; rfl

def cycle (x : Fin 3) : Fin 3 := if x = 0 then 1 else if x = 1 then 2 else 0
def table (x y w : Fin 3) : Fin 3 := if x = cycle w ∧ y = 1 then 1 else 0

def model : SymbolInterp Nat (Fin 3) where
  op
    | 1, [] => 1
    | 2, [x] => cycle x
    | 3, [x,y,w] => table x y w
    | _, _ => 0

theorem all_inputs : ∀ y : Fin 3, table y y y = 0 ∧
    table (cycle y) 1 y = cycle (table (table (cycle y) 1 y) y (cycle (table 0 1 1))) :=
  by decide

theorem separates : Separates model (fun _ => 0) Z full := by
  constructor
  · intro r hr ρ
    simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact (all_inputs (ρ 0)).1
    · exact (all_inputs (ρ 0)).2
  · exact (by decide : cycle 0 ≠ cycle (cycle 0))

theorem legal : Legal (rules Z full) := by
  rw [← legal_iff]
  simp [legalB,rules,left,right,full,expr,F,S,Z,X,GroundConstantReduction.atom,Term.varOccurrences]

theorem result : NonOmegaOverlapping (rules Z full) ∧
    UNconv (rules Z full) ∧ UNred (rules Z full) :=
  ⟨no_omega _ _,by_model separates legal⟩

end ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction

#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.expr
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.full
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.short
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.obstruction
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.excludes
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.full_excludes
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.short_excludes
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.lower
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.cycle
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.table
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.model
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.all_inputs
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.separates
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.legal
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.result
