import ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint

set_option autoImplicit false

/-!
# The image condition for the twice-nested call

The rule F(x,x,x) = S(A(A(x))) uses A(x) = F(x,S(0),x).
A separating completion needs two distinct moved points in the image
of S, one of them S(0). A missing preimage of zero is compatible with
this condition even on three elements.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.NestedPreimage

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint

variable {M : Type*}

def A (x : T) := F x (S Z) x
def twice : T := S (A (A X))
def readA (I : SymbolInterp Nat M) (x : M) := f I x (u I) x
def AdmitsTwo (o : M) (g : M → M) : Prop :=
  ∃ I : SymbolInterp Nat M, z I = o ∧ s I = g ∧ Separates I (fun _ => o) twice Z

theorem at_diag {I : SymbolInterp Nat M} (h : I.RulesHold (rules twice Z)) (x : M) :
    f I x x x = s I (readA I (readA I x)) := by
  have p := h (left twice) (by simp [rules]) (fun _ => x)
  simpa only [twice,A,X,F,S,Z,atom,left,SymbolInterp.eval,SymbolInterp.evalList,readA,f,s,u,z] using p

theorem at_curve {I : SymbolInterp Nat M} (h : I.RulesHold (rules twice Z)) (x : M) :
    f I (s I x) (u I) x = z I := by
  have p := h (right Z) (by simp [rules]) (fun _ => x)
  simpa only [X,F,S,Z,atom,right,SymbolInterp.eval,SymbolInterp.evalList,f,s,u,z] using p

theorem necessary {I : SymbolInterp Nat M} {ρ : Nat → M} (h : Separates I ρ twice Z) :
    u I ≠ s I (u I) ∧ ∃ v, s I v ≠ u I ∧ s I (s I v) ≠ s I v := by
  have e : u I ≠ s I (u I) := by
    simpa only [S,Z,atom,SymbolInterp.eval,SymbolInterp.evalList,u,s,z] using h.2
  let w := readA I (u I)
  have eq : w = s I (readA I w) := at_diag h.1 (u I)
  have diff : w ≠ u I := by
    intro wu
    apply e
    calc
      u I = w := wu.symm
      _ = s I (readA I w) := eq
      _ = s I (u I) := congrArg (s I) ((congrArg (readA I) wu).trans wu)
  refine ⟨e,readA I w,?_⟩
  rw [← eq]
  refine ⟨diff,?_⟩
  intro fixed
  have q := at_curve h.1 w
  rw [fixed] at q
  exact diff (eq.trans (congrArg (s I) q))

def channel [DecidableEq M] (o : M) (g : M → M) (v x : M) : M :=
  if x = g o then g v else if x = g v then v else o

def fillTwo [DecidableEq M] (o : M) (g : M → M) (v x y t : M) : M :=
  if x = y ∧ y = t then g (channel o g v (channel o g v x))
  else if x = t ∧ y = g o then channel o g v x else o

def completeTwo [DecidableEq M] (o : M) (g : M → M) (v : M) : SymbolInterp Nat M where
  op
    | 2,[x] => g x
    | 3,[a,b,c] => fillTwo o g v a b c
    | _,_ => o

theorem read_channel [DecidableEq M] {o v : M} {g : M → M} (ne : g v ≠ g o) (x : M) :
    fillTwo o g v x (g o) x = channel o g v x := by
  by_cases eq : x = g o
  · subst x; simp [fillTwo,channel,ne]
  · simp [fillTwo,eq]

theorem complete_curve [DecidableEq M] {o v : M} {g : M → M}
    (n : g o ≠ g (g o)) (m : g (g v) ≠ g v) (y : M) :
    fillTwo o g v (g y) (g o) y = o := by
  have clash : ¬ (g y = g o ∧ g o = y) := by
    rintro ⟨a,b⟩;subst y;exact n a.symm
  by_cases e : g y = y
  · have a : y ≠ g o := by intro h;subst y;exact n e.symm
    have b : y ≠ g v := by intro h;subst y;exact m e
    rw [fillTwo,if_neg clash]
    simp [e,channel,a,b]
  · simp [fillTwo,clash,e]

theorem image_iff (o : M) (g : M → M) :
    AdmitsTwo o g ↔ g o ≠ g (g o) ∧ ∃ v, g v ≠ g o ∧ g (g v) ≠ g v := by
  classical
  constructor
  · rintro ⟨I,rfl,rfl,h⟩
    exact necessary h
  · rintro ⟨n,v,ne,m⟩
    refine ⟨completeTwo o g v,rfl,rfl,?_,?_⟩
    · intro r hr ρ
      simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl
      · simp only [left,twice,A,F,S,X,Z,atom,SymbolInterp.eval,SymbolInterp.evalList]
        change fillTwo o g v (ρ 0) (ρ 0) (ρ 0) =
          g (fillTwo o g v (fillTwo o g v (ρ 0) (g o) (ρ 0)) (g o)
            (fillTwo o g v (ρ 0) (g o) (ρ 0)))
        rw [read_channel ne (ρ 0),read_channel ne]
        simp [fillTwo]
      · simp only [right,F,S,X,Z,atom,SymbolInterp.eval,SymbolInterp.evalList]
        exact complete_curve n m (ρ 0)
    · simp only [S,Z,atom,SymbolInterp.eval,SymbolInterp.evalList]
      exact n

def cycle (i : Fin 3) : Fin 3 := if i = 1 then 2 else 1
def tailFixed (i : Fin 3) : Fin 3 := if i = 0 then 1 else 2

theorem missed_zero : (∀ x, cycle x ≠ 0) ∧ AdmitsTwo 0 cycle :=
  ⟨by decide,(image_iff 0 cycle).mpr ⟨by decide,1,by decide⟩⟩

theorem obstruction : ¬ AdmitsTwo 0 tailFixed := by rw [image_iff]; decide

theorem two_values : AdmitsTwo false Bool.not :=
  (image_iff false Bool.not).mpr ⟨by decide,true,by decide⟩

theorem legal_two : Legal (rules twice Z) := by
  rw [← legal_iff]
  simp [legalB,rules,left,right,twice,A,F,S,Z,X,atom,Term.varOccurrences]

theorem twice_unique : UNconv (rules twice Z) ∧ UNred (rules twice Z) := by
  obtain ⟨I,_,_,h⟩ := two_values
  exact by_model h legal_two

end ObservationBoundary.Meta.UniqueNormalization.NestedPreimage

#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.A
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.twice
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.readA
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.AdmitsTwo
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.at_diag
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.at_curve
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.necessary
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.channel
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.fillTwo
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.completeTwo
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.read_channel
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.complete_curve
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.image_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.cycle
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.tailFixed
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.missed_zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.obstruction
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.two_values
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.legal_two
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.twice_unique
