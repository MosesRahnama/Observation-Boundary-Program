import ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation

set_option autoImplicit false

namespace ObservationBoundary.Test.ThreeArgumentSeparationReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation

def I : T := atom 1
def deep : T :=
  S (F I I (F (S (F X X Z)) (S (S I)) (S (F X I Z))))

def swap (x : Fin 3) : Fin 3 := if x = 0 then 1 else if x = 1 then 0 else 2

def table (x y z : Fin 3) : Fin 3 :=
  if (x,y,z) ∈ [(0,0,0),(2,2,2),(2,1,0)] then 1 else
  if (x,y,z) ∈ [(1,1,1),(1,1,2)] then 2 else 0

def interpretation : SymbolInterp Nat (Fin 3) where
  op
    | 1,[] => 1
    | 2,[x] => swap x
    | 3,[x,y,z] => table x y z
    | _,_ => 0

theorem finite_test :
    ∀ x : Fin 3,
      table x x x = swap (table 1 1
        (table (swap (table x x 0)) (swap (swap 1)) (swap (table x 1 0)))) ∧
      table (swap x) (swap 0) x = 0 := by decide

theorem valid : interpretation.RulesHold (rules deep Z) := by
  intro r hr ρ
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · simp only [left,deep,X,I,Z,atom,S,F,SymbolInterp.eval,SymbolInterp.evalList]
    exact (finite_test (ρ 0)).1
  · simp only [right,X,Z,atom,S,F,SymbolInterp.eval,SymbolInterp.evalList]
    exact (finite_test (ρ 0)).2

theorem separated : Separates interpretation (fun _ => 0) deep Z := by
  refine ⟨valid,?_⟩
  simp only [S,Z,atom,SymbolInterp.eval,SymbolInterp.evalList]
  exact (by decide : swap 0 ≠ swap (swap 0))

theorem safe : Legal (rules deep Z) := by
  rw [← legal_iff]
  simp [legalB,rules,left,right,deep,F,S,I,Z,X,atom,Term.varOccurrences]

theorem deep_unique :
    NonOmegaOverlapping (rules deep Z) ∧ UNconv (rules deep Z) ∧ UNred (rules deep Z) :=
  ⟨no_omega _ _,by_model separated safe⟩

theorem criterion_import (a b : T) (hv : Legal (rules a b)) :
    UNconv (rules a b) ↔ ¬ conv (rules a b) (S Z) (S (S Z)) :=
  criterion hv

end ObservationBoundary.Test.ThreeArgumentSeparationReach

#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.S
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.F
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.X
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.Z
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.left
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.right
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.rules
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.heads
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.split_rel
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.apart
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.sub_shapes
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.no_omega
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.cross
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.noE_of_pair
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.normal_app
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.normal_S
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.pair_of_UN
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.criterion
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.overlap_criterion
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.Separates
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.by_model
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation.model_iff
#check @ObservationBoundary.Test.ThreeArgumentSeparationReach.I
#check @ObservationBoundary.Test.ThreeArgumentSeparationReach.deep
#check @ObservationBoundary.Test.ThreeArgumentSeparationReach.swap
#check @ObservationBoundary.Test.ThreeArgumentSeparationReach.table
#check @ObservationBoundary.Test.ThreeArgumentSeparationReach.interpretation
#check @ObservationBoundary.Test.ThreeArgumentSeparationReach.finite_test
#check @ObservationBoundary.Test.ThreeArgumentSeparationReach.valid
#check @ObservationBoundary.Test.ThreeArgumentSeparationReach.separated
#check @ObservationBoundary.Test.ThreeArgumentSeparationReach.safe
#check @ObservationBoundary.Test.ThreeArgumentSeparationReach.deep_unique
#check @ObservationBoundary.Test.ThreeArgumentSeparationReach.criterion_import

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
#print axioms ObservationBoundary.Test.ThreeArgumentSeparationReach.I
#print axioms ObservationBoundary.Test.ThreeArgumentSeparationReach.deep
#print axioms ObservationBoundary.Test.ThreeArgumentSeparationReach.swap
#print axioms ObservationBoundary.Test.ThreeArgumentSeparationReach.table
#print axioms ObservationBoundary.Test.ThreeArgumentSeparationReach.interpretation
#print axioms ObservationBoundary.Test.ThreeArgumentSeparationReach.finite_test
#print axioms ObservationBoundary.Test.ThreeArgumentSeparationReach.valid
#print axioms ObservationBoundary.Test.ThreeArgumentSeparationReach.separated
#print axioms ObservationBoundary.Test.ThreeArgumentSeparationReach.safe
#print axioms ObservationBoundary.Test.ThreeArgumentSeparationReach.deep_unique
#print axioms ObservationBoundary.Test.ThreeArgumentSeparationReach.criterion_import
