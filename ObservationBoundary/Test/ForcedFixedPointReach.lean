import ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint

set_option autoImplicit false

namespace ObservationBoundary.Test.ForcedFixedPointReach

open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation
open ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint

theorem no_binary (I : SymbolInterp Nat (Fin 2)) (ρ : Nat → Fin 2) :
    ¬ Separates I ρ out Z := by
  intro h
  have l := lower h
  simp at l

theorem no_fixed_point_free {M : Type*} (I : SymbolInterp Nat M)
    (h : ∀ x, s I x ≠ x) : ¬ I.RulesHold (rules out Z) :=
  fun ok => h _ (fixed_point ok)

theorem attains : Separates model (fun _ => 0) out Z ∧
    Fintype.card (Fin 3) = 3 ∧ UNconv (rules out Z) ∧ UNred (rules out Z) :=
  ⟨separates,by simp,result.2⟩

def swapFirst (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | 1 => 0
  | n+2 => n+2

theorem infinite_table : Admits 0 swapFirst :=
  (admits_iff 0 swapFirst).mpr ⟨by decide,2,rfl⟩

theorem every_finite_size (n : Nat) :
    (∃ (o : Fin n) (g : Fin n → Fin n), Admits o g) ↔ 3 ≤ n := by
  constructor
  · rintro ⟨o,_,I,_,_,h⟩
    simpa using lower h
  · intro h
    let o : Fin n := ⟨0, by omega⟩
    let a : Fin n := ⟨1, by omega⟩
    let w : Fin n := ⟨2, by omega⟩
    let g : Fin n → Fin n := fun x => if x = o then a else if x = a then o else x
    have ao : a ≠ o := by simp [a,o]
    have wo : w ≠ o := by simp [w,o]
    have wa : w ≠ a := by simp [w,a]
    refine ⟨o,g,(admits_iff _ _).mpr ⟨?_,w,?_⟩⟩
    · simp [g,ao]
    · simp [g,wo,wa]

end ObservationBoundary.Test.ForcedFixedPointReach

#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.out
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.z
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.s
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.f
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.u
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.point
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.diagonal
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.curve
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.fixed_point
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.forced
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.distinct
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.lower
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.next
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.table
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.model
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.all_inputs
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.model_valid
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.separates
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.legal
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.result
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.Admits
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.fill
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.completeTable
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.fill_diagonal
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.fill_curve
#check @ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint.admits_iff
#check @ObservationBoundary.Test.ForcedFixedPointReach.no_binary
#check @ObservationBoundary.Test.ForcedFixedPointReach.no_fixed_point_free
#check @ObservationBoundary.Test.ForcedFixedPointReach.attains
#check @ObservationBoundary.Test.ForcedFixedPointReach.swapFirst
#check @ObservationBoundary.Test.ForcedFixedPointReach.infinite_table
#check @ObservationBoundary.Test.ForcedFixedPointReach.every_finite_size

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
#print axioms ObservationBoundary.Test.ForcedFixedPointReach.no_binary
#print axioms ObservationBoundary.Test.ForcedFixedPointReach.no_fixed_point_free
#print axioms ObservationBoundary.Test.ForcedFixedPointReach.attains
#print axioms ObservationBoundary.Test.ForcedFixedPointReach.swapFirst
#print axioms ObservationBoundary.Test.ForcedFixedPointReach.infinite_table
#print axioms ObservationBoundary.Test.ForcedFixedPointReach.every_finite_size
