import ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains

set_option autoImplicit false

namespace ObservationBoundary.Test.EffectiveDomainsReach

open ObservationBoundary.Meta.UniqueNormalization.Normalization
open ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains

def stopped (_ _ : Unit) : Prop := False

def unitLanguages : Languages stopped Bool where
  mem c _ := c = true
  normal := true
  compl := Bool.not
  pre c := c
  sat c := c
  equal a b := a == b
  normal_spec _ := by simp [NF,stopped]
  compl_spec c _ := by cases c <;> decide
  pre_spec c x := ⟨fun h => ⟨x,.refl,h⟩,fun ⟨_,_,h⟩ => h⟩
  sat_spec c x := ⟨fun h => ⟨x,.refl _,h⟩,fun ⟨_,_,h⟩ => h⟩
  equal_spec a b := by cases a <;> cases b <;> simp

def unitPairs : Pairs stopped Bool where
  mem c _ _ := c = true
  leftNF := true
  rightNF := true
  diagonal := true
  steps := true
  conversion := true
  fork := true
  inter a b := a && b
  subset a b := (!a) || b
  left_spec _ _ := by simp [NF,stopped]
  right_spec _ _ := by simp [NF,stopped]
  diagonal_spec x y := ⟨fun _ => Subsingleton.elim x y, fun _ => rfl⟩
  steps_spec x y := by cases x; cases y; exact ⟨fun _ => .refl, fun _ => rfl⟩
  conversion_spec x y := by cases x; cases y; exact ⟨fun _ => .refl _, fun _ => rfl⟩
  fork_spec x y := by cases x; cases y; exact ⟨fun _ => ⟨(),.refl,.refl⟩, fun _ => rfl⟩
  inter_spec a b _ _ := by cases a <;> cases b <;> decide
  subset_spec a b := by cases a <;> cases b <;> simp

theorem executable :
    [testDN unitLanguages, testNC unitLanguages, testUNR unitPairs, testUNC unitPairs,
      testNFP unitPairs] = [true,true,true,true,true] := by decide

variable {X : Type} {R : X → X → Prop} {C : Type} {x y z : X}

theorem two_endpoints (P : Pairs R C) (xy : Star R x y) (xz : Star R x z)
    (ny : NF R y) (nz : NF R z) (ne : y ≠ z) : testUNR P = false := by
  cases h : testUNR P with
  | false => rfl
  | true => exact (ne ((testUNR_spec P).mp h ny nz xy xz)).elim

theorem missed_endpoint (P : Pairs R C) (ny : NF R y) (xy : Conv R x y)
    (miss : ¬ Star R x y) : testNFP P = false := by
  cases h : testNFP P with
  | false => rfl
  | true => exact (miss ((testNFP_spec P).mp h ny xy)).elim

theorem agreement (L : Languages R C) {B : Type} (P : Pairs R B)
    (u : testUNC P = true) : testDN L = testNFP P ∧ testNC L = testNFP P := by
  have h := (testUNC_spec P).mp u
  have d := (testDN_property L h).trans (testNFP_spec P).symm
  have c := (testNC_property L h).trans (testNFP_spec P).symm
  revert d c
  cases testDN L <;> cases testNC L <;> cases testNFP P <;> simp

end ObservationBoundary.Test.EffectiveDomainsReach

#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.Languages
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.normalizing
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.convertible
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.hereditary
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.normalizing_spec
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.convertible_spec
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.hereditary_spec
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testDN
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testNC
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testDN_spec
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testNC_spec
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testDN_property
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testNC_property
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.Pairs
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.normalPairs
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testUNR
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testUNC
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testNFP
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testUNR_spec
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testUNC_spec
#check @ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testNFP_spec
#check @ObservationBoundary.Test.EffectiveDomainsReach.stopped
#check @ObservationBoundary.Test.EffectiveDomainsReach.unitLanguages
#check @ObservationBoundary.Test.EffectiveDomainsReach.unitPairs
#check @ObservationBoundary.Test.EffectiveDomainsReach.executable
#check @ObservationBoundary.Test.EffectiveDomainsReach.two_endpoints
#check @ObservationBoundary.Test.EffectiveDomainsReach.missed_endpoint
#check @ObservationBoundary.Test.EffectiveDomainsReach.agreement

#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.Languages
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.normalizing
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.convertible
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.hereditary
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.normalizing_spec
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.convertible_spec
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.hereditary_spec
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testDN
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testNC
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testDN_spec
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testNC_spec
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testDN_property
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testNC_property
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.Pairs
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.normalPairs
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testUNR
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testUNC
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testNFP
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testUNR_spec
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testUNC_spec
#print axioms ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains.testNFP_spec
#print axioms ObservationBoundary.Test.EffectiveDomainsReach.stopped
#print axioms ObservationBoundary.Test.EffectiveDomainsReach.unitLanguages
#print axioms ObservationBoundary.Test.EffectiveDomainsReach.unitPairs
#print axioms ObservationBoundary.Test.EffectiveDomainsReach.executable
#print axioms ObservationBoundary.Test.EffectiveDomainsReach.two_endpoints
#print axioms ObservationBoundary.Test.EffectiveDomainsReach.missed_endpoint
#print axioms ObservationBoundary.Test.EffectiveDomainsReach.agreement
