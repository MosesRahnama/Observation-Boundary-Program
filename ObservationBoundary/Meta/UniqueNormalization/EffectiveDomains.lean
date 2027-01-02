import ObservationBoundary.Meta.UniqueNormalization.NormalizationDomains
set_option autoImplicit false

/-!
# Effective domain constructions

Unary languages suffice for the two domain equalities. Pair languages
with a common-ancestor relation also decide uniqueness by reduction,
uniqueness by conversion and the normal-form property. The two sets of
hypotheses are separate. Neither fixes a carrier or a representation.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains

open ObservationBoundary.Meta.UniqueNormalization.Normalization

universe u v
variable {X : Type u} {R : X → X → Prop} {Code : Type v}

structure Languages (R : X → X → Prop) (Code : Type v) where
  mem : Code → X → Prop
  normal : Code
  compl : Code → Code
  pre : Code → Code
  sat : Code → Code
  equal : Code → Code → Bool
  normal_spec : ∀ x, mem normal x ↔ NF R x
  compl_spec : ∀ c x, mem (compl c) x ↔ ¬ mem c x
  pre_spec : ∀ c x, mem (pre c) x ↔ ∃ y, Star R x y ∧ mem c y
  sat_spec : ∀ c x, mem (sat c) x ↔ ∃ y, Conv R x y ∧ mem c y
  equal_spec : ∀ a b, equal a b = true ↔ ∀ x, mem a x ↔ mem b x

variable (L : Languages R Code)

def normalizing := L.pre L.normal
def convertible := L.sat L.normal
def hereditary := L.compl (L.pre (L.compl (normalizing L)))

theorem normalizing_spec (x : X) : L.mem (normalizing L) x ↔ Normalizes R x := by
  simp only [normalizing, L.pre_spec, L.normal_spec, Normalizes, and_comm]

theorem convertible_spec (x : X) : L.mem (convertible L) x ↔ ConvertsToNF R x := by
  simp only [convertible, L.sat_spec, L.normal_spec, ConvertsToNF, and_comm]

theorem hereditary_spec (x : X) :
    L.mem (hereditary L) x ↔ HereditarilyNormalizes R x := by
  simp only [hereditary, L.compl_spec, L.pre_spec, normalizing_spec]
  exact ⟨fun h y xy => Classical.byContradiction (fun ny => h ⟨y,xy,ny⟩),
    fun h ⟨y,xy,ny⟩ => ny (h y xy)⟩

def testDN := L.equal (hereditary L) (normalizing L)
def testNC := L.equal (normalizing L) (convertible L)

theorem testDN_spec : testDN L = true ↔ HereditarilyNormalizes R = Normalizes R := by
  simp only [testDN,L.equal_spec,hereditary_spec,normalizing_spec,funext_iff,eq_iff_iff]

theorem testNC_spec : testNC L = true ↔ Normalizes R = ConvertsToNF R := by
  simp only [testNC,L.equal_spec,normalizing_spec,convertible_spec,funext_iff,eq_iff_iff]

theorem testDN_property (h : UNC R) : testDN L = true ↔ NFP R := by
  rw [testDN_spec]
  exact (nfp_iff_hereditary_eq_normalizes h).symm

theorem testNC_property (h : UNC R) : testNC L = true ↔ NFP R := by
  rw [testNC_spec]
  exact (nfp_iff_normalizes_eq_convertsToNF h).symm

structure Pairs (R : X → X → Prop) (Code : Type v) where
  mem : Code → X → X → Prop
  leftNF : Code
  rightNF : Code
  diagonal : Code
  steps : Code
  conversion : Code
  fork : Code
  inter : Code → Code → Code
  subset : Code → Code → Bool
  left_spec : ∀ x y, mem leftNF x y ↔ NF R x
  right_spec : ∀ x y, mem rightNF x y ↔ NF R y
  diagonal_spec : ∀ x y, mem diagonal x y ↔ x = y
  steps_spec : ∀ x y, mem steps x y ↔ Star R x y
  conversion_spec : ∀ x y, mem conversion x y ↔ Conv R x y
  fork_spec : ∀ x y, mem fork x y ↔ ∃ t, Star R t x ∧ Star R t y
  inter_spec : ∀ a b x y, mem (inter a b) x y ↔ mem a x y ∧ mem b x y
  subset_spec : ∀ a b, subset a b = true ↔ ∀ x y, mem a x y → mem b x y

variable (P : Pairs R Code)

def normalPairs := P.inter P.leftNF P.rightNF
def testUNR := P.subset (P.inter (normalPairs P) P.fork) P.diagonal
def testUNC := P.subset (P.inter (normalPairs P) P.conversion) P.diagonal
def testNFP := P.subset (P.inter P.rightNF P.conversion) P.steps

theorem testUNR_spec : testUNR P = true ↔ UNR R := by
  simp only [testUNR, normalPairs, P.subset_spec, P.inter_spec, P.left_spec,
    P.right_spec, P.fork_spec, P.diagonal_spec]
  constructor
  · intro h t x y nx ny tx ty
    exact h x y ⟨⟨nx,ny⟩,t,tx,ty⟩
  · rintro h x y ⟨⟨nx,ny⟩,t,tx,ty⟩
    exact h nx ny tx ty

theorem testUNC_spec : testUNC P = true ↔ UNC R := by
  simp only [testUNC, normalPairs, P.subset_spec, P.inter_spec, P.left_spec,
    P.right_spec, P.conversion_spec, P.diagonal_spec]
  constructor
  · intro h x y nx ny xy
    exact h x y ⟨⟨nx,ny⟩,xy⟩
  · rintro h x y ⟨⟨nx,ny⟩,xy⟩
    exact h nx ny xy

theorem testNFP_spec : testNFP P = true ↔ NFP R := by
  simp only [testNFP, P.subset_spec, P.inter_spec, P.right_spec, P.conversion_spec,
    P.steps_spec]
  constructor
  · intro h x y ny xy
    exact h x y ⟨ny,xy⟩
  · rintro h x y ⟨ny,xy⟩
    exact h ny xy

end ObservationBoundary.Meta.UniqueNormalization.EffectiveDomains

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
