import ObservationBoundary.Meta.UniqueNormalization.ConservativePolicies
import ObservationBoundary.Meta.UniqueNormalization.NormalizerForests

/-!
# Prescribing conversion instead of a normalizer

All relations live on an arbitrary type. The first criterion includes
infinite carriers. The second classifies natural unit ranks and identifies
the residual value at a normal form.
-/
set_option autoImplicit false

namespace ObservationBoundary.Meta.UniqueNormalization.ConversionForests
open ObservationBoundary.Meta.UniqueNormalization.Normalization

universe u
variable {X : Type u} {L E R S : X → X → Prop} {n : X → X}

def Inside (L E : X → X → Prop) (x y : X) := L x y ∧ E x y

def HasForest (L E : X → X → Prop) : Prop :=
  ∃ S : X → X → Prop, Subrel S L ∧ FunctionalRel S ∧ SN S ∧
    ∀ x y, Conv S x y ↔ E x y

def Terminal (R : X → X → Prop) : Prop := ∀ x, ∃ t, Star R x t ∧ SinkSCC R t

def Directed (L E : X → X → Prop) : Prop :=
  ∀ ⦃x y⦄, E x y → ∃ z, Star L x z ∧ Star L y z

theorem functional_cr (h : FunctionalRel S) : CR S := by
  have comparable : ∀ ⦃x y z⦄, Star S x y → Star S x z → Star S y z ∨ Star S z y := by
    intro x y z p
    induction p using Relation.ReflTransGen.head_induction_on generalizing z with
    | refl => exact fun q => .inl q
    | @head a b edge _ ih =>
      intro q
      by_cases ha : a = z
      · subst z
        exact .inr (.head edge (by assumption))
      obtain ⟨c,ac,cz⟩ := star_first q ha
      have eq := h edge ac
      subst c
      exact ih cz
  intro x y z xy xz
  rcases comparable xy xz with yz|zy
  · exact ⟨z,yz,.refl⟩
  · exact ⟨y,.refl,zy⟩

theorem within_class (e : Equivalence E) {x y} (p : Star (Inside L E) x y) : E x y := by
  induction p with
  | refl => exact e.refl _
  | tail _ h ih => exact e.trans ih h.2

theorem forest_necessary (h : HasForest L E) :
    Equivalence E ∧ Directed (Inside L E) E ∧ Terminal (Inside L E) := by
  obtain ⟨S,sl,sf,sn,eq⟩ := h
  have e : Equivalence E :=
    ⟨fun x => (eq x x).mp (.refl x),
     fun {x y} xy => (eq y x).mp (.symm _ _ ((eq x y).mpr xy)),
     fun {x y z} xy yz => (eq x z).mp (.trans _ _ _ ((eq x y).mpr xy) ((eq y z).mpr yz))⟩
  have sub : Subrel S (Inside L E) := fun x y r => ⟨sl r,(eq _ _).mp (.rel x y r)⟩
  have cr := functional_cr sf
  refine ⟨e,?_,?_⟩
  · intro x y xy
    obtain ⟨z,xz,yz⟩ := join_of_conv cr ((eq _ _).mpr xy)
    exact ⟨z,star_mono sub xz,star_mono sub yz⟩
  · intro x
    obtain ⟨t,hn,xt⟩ := wn_of_sn sn x
    refine ⟨t,star_mono sub xt,(sinkSCC_iff_return t).mpr ?_⟩
    intro y ty
    exact star_mono sub (nfp_of_cr cr hn ((eq _ _).mpr (e.symm (within_class e ty))))

/-- Any normalizer-invariant path to its value can stop on its first visit. -/
theorem trim {x z : X} (p : Star R x z)
    (inv : ∀ ⦃x y⦄, R x y → n x = n y) (e : z = n x) :
    Star (AllowedRel R n) x z := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b ab _ ih =>
    by_cases h : a = n a
    · rw [e,h.symm]
    · exact .head ⟨ab,h,inv ab⟩ (ih (e.trans (inv ab)))

def Destination (L E : X → X → Prop) (x z : X) : Prop :=
  ∀ y, E x y → Star (Inside L E) y z

theorem terminal_destination (e : Equivalence E) (dir : Directed (Inside L E) E)
    (t : Terminal (Inside L E)) (x : X) : ∃ z, Destination L E x z := by
  obtain ⟨z,xz,hz⟩ := t x
  refine ⟨z,?_⟩
  intro y xy
  obtain ⟨u,yu,zu⟩ := dir (e.trans (e.symm xy) (within_class e xz))
  exact yu.trans ((sinkSCC_iff_return z).mp hz _ zu)

theorem forest_of_destinations (e : Equivalence E)
    (all : ∀ x, ∃ z, Destination L E x z) : HasForest L E := by
  classical
  let f : X → X := fun x => @Classical.epsilon X ⟨x⟩ (Destination L E x)
  have path (x) : Star (Inside L E) x (f x) := by
    haveI : Nonempty X := ⟨x⟩
    exact (Classical.epsilon_spec (all x)) x (e.refl x)
  have compat {x y} (h : E x y) : f x = f y := by
    have eq : Destination L E x = Destination L E y := by
      funext z
      exact propext ⟨fun hx w yw => hx w (e.trans h yw), fun hy w xw => hy w (e.trans (e.symm h) xw)⟩
    unfold f
    rw [eq]
  have real : Realizes (AllowedRel (Inside L E) f) f :=
    (allowed_realizes_iff _).mpr (fun x => trim (path x) (fun _ _ st => compat st.2) rfl)
  obtain ⟨S,hs,sub,fn,sn⟩ := exists_functional_realization_subrel real
  refine ⟨S,fun _ _ h => (sub h).1.1,fn,sn,?_⟩
  intro x y
  rw [hs.conv_iff]
  refine ⟨?_,compat⟩
  intro eq
  have left := within_class e (path x)
  rw [eq] at left
  exact e.trans left (e.symm (within_class e (path y)))

theorem forest_iff (L E : X → X → Prop) :
    HasForest L E ↔ Equivalence E ∧ Directed (Inside L E) E ∧ Terminal (Inside L E) :=
  ⟨forest_necessary,fun ⟨e,d,t⟩ => forest_of_destinations e (terminal_destination e d t)⟩

theorem finite_forest_iff [Fintype X] (L E : X → X → Prop) :
    HasForest L E ↔ Equivalence E ∧ Directed (Inside L E) E := by
  rw [forest_iff]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun x => finite_reaches_sinkSCC x⟩⟩

theorem conversion_iff (R : X → X → Prop) :
    HasForest R (Conv R) ↔ CR R ∧ Terminal R := by
  have e : Equivalence (Conv R) :=
    ⟨fun _ => .refl _, fun h => .symm _ _ h, fun h k => .trans _ _ _ h k⟩
  have eq : Inside R (Conv R) = R := by
    funext x y
    exact propext ⟨fun h => h.1,fun h => ⟨h,.rel _ _ h⟩⟩
  rw [forest_iff,eq]
  exact ⟨fun ⟨_,dir,t⟩ => ⟨fun _ _ _ xy xz =>
    dir (.trans _ _ _ (.symm _ _ (conv_of_star xy)) (conv_of_star xz)),t⟩,
    fun ⟨cr,t⟩ => ⟨e,fun _ _ h => join_of_conv cr h,t⟩⟩

theorem finite_confluence [Fintype X] (R : X → X → Prop) :
    HasForest R (Conv R) ↔ CR R := by
  rw [conversion_iff]
  exact ⟨And.left,fun h => ⟨h,fun x => finite_reaches_sinkSCC x⟩⟩

/-- Confluence on an infinite chain need not give a terminating selector. -/
def Next (i j : Nat) := j = i + 1

theorem successor_chain : CR Next ∧ ¬ HasForest Next (Conv Next) := by
  have fn : FunctionalRel Next := fun _ _ _ a b => a.trans b.symm
  refine ⟨functional_cr fn, ?_⟩
  intro h
  obtain ⟨z,_,hz⟩ := ((conversion_iff _).mp h).2 0
  have back := (sinkSCC_iff_return z).mp hz (z+1) (.single rfl)
  have le {a b : Nat} (p : Star Next a b) : a ≤ b := by
    induction p with
    | refl => exact le_rfl
    | tail _ e ih => exact ih.trans (e.symm ▸ Nat.le_succ _)
  exact Nat.not_succ_le_self z (le back)

/-- The common endpoint is fixed by the normalizer, but the rank there may be positive. -/
def UnitRank (R : X → X → Prop) (w : X → Nat) :=
  ∀ ⦃x y⦄, R x y → w x = w y + 1

def EqualLengths (R : X → X → Prop) (n : X → X) :=
  ∀ x p q, PathLen R p x (n x) → PathLen R q x (n x) → p = q

theorem path_sum {w : X → Nat} (h : UnitRank R w) {k : Nat} {x y : X}
    (p : PathLen R k x y) : w x = w y + k := by
  induction p with
  | nil => rfl
  | cons r _ ih => rw [h r,ih,Nat.add_assoc]

theorem unit_formula (real : Realizes R n) {w : X → Nat} (h : UnitRank R w) (x : X) :
    w x = w (n x) + RootDistance R n x := path_sum h (rootDistance_spec (real.reaches x))

theorem fixed_of_unit (real : Realizes R n) {w : X → Nat} (h : UnitRank R w) :
    ShortestRel R n = R := by
  funext x y
  refine propext ⟨And.left, ?_⟩
  intro r
  have step := h r
  rw [unit_formula real h x,unit_formula real h y,real.step_invariant r,Nat.add_assoc] at step
  exact ⟨r,Nat.add_left_cancel step⟩

theorem lengths_iff_fixed (real : Realizes R n) :
    EqualLengths R n ↔ ShortestRel R n = R := by
  constructor
  · intro lengths
    funext x y
    apply propext
    refine ⟨And.left,?_⟩
    intro r
    have tail := rootDistance_spec (real.reaches y)
    have step : PathLen R (RootDistance R n y + 1) x (n x) := by
      rw [real.step_invariant r]
      exact .cons r tail
    exact ⟨r,lengths x _ _ (rootDistance_spec (real.reaches x)) step⟩
  · intro eq x p q hp hq
    rw [← eq] at hp hq
    exact (shortest_complete_length real hp).trans (shortest_complete_length real hq).symm

theorem unit_iff_fixed (real : Realizes R n) :
    (∃ w, UnitRank R w) ↔ ShortestRel R n = R := by
  refine ⟨fun ⟨_,h⟩ => fixed_of_unit real h, ?_⟩
  intro eq
  exact ⟨RootDistance R n, fun x y h => (show ShortestRel R n x y by rwa [eq]).2⟩

theorem ranks_iff (real : Realizes R n) (w : X → Nat) :
    UnitRank R w ↔ ShortestRel R n = R ∧
      ∃ offset : X → Nat, ∀ x, w x = offset (n x) + RootDistance R n x := by
  constructor
  · intro h
    exact ⟨fixed_of_unit real h,w,unit_formula real h⟩
  · rintro ⟨eq,offset,form⟩ x y r
    have edge : ShortestRel R n x y := by rwa [eq]
    rw [form x,form y,real.step_invariant r,edge.2,Nat.add_assoc]

theorem least_unit (real : Realizes R n) (eq : ShortestRel R n = R) :
    IsLeast {w : X → Nat | UnitRank R w} (RootDistance R n) := by
  refine ⟨fun x y h => (show ShortestRel R n x y by rwa [eq]).2, ?_⟩
  intro w hw x
  have hx := unit_formula real hw x
  exact hx.symm ▸ Nat.le_add_left _ _

/-- The output relation need only preserve the specified conversion.
Functionality supplies confluence. -/
def Selector (L E S : X → X → Prop) : Prop :=
  Subrel S L ∧ FunctionalRel S ∧ ∀ x y, Conv S x y ↔ E x y

def HasSelector (L E : X → X → Prop) : Prop := ∃ S, Selector L E S

theorem forest_selector (h : HasForest L E) : HasSelector L E := by
  obtain ⟨S,sl,fn,_,eq⟩ := h
  exact ⟨S,sl,fn,eq⟩

theorem forced_normalization (h : Selector L E S)
    (target : ∀ x, ∃ y, E x y ∧ NF L y) : SN S := by
  obtain ⟨sub,fn,eq⟩ := h
  have cr := functional_cr fn
  have wn : WN S := by
    intro x
    obtain ⟨y,xy,ny⟩ := target x
    have sy : NF S y := fun _ r => ny _ (sub r)
    exact ⟨y,sy,nfp_of_cr cr sy ((eq x y).mpr xy)⟩
  obtain ⟨n,real⟩ := exists_normalizer_iff_wn_cr.mpr ⟨wn,cr⟩
  exact functional_realizes_sn real fn

theorem selector_iff_forest (target : ∀ x, ∃ y, E x y ∧ NF L y) :
    HasSelector L E ↔ HasForest L E := by
  refine ⟨?_,forest_selector⟩
  rintro ⟨S,h⟩
  exact ⟨S,h.1,h.2.1,forced_normalization h target,h.2.2⟩

theorem terminal_of_wn (w : WN R) : Terminal R := by
  intro x
  obtain ⟨r,nr,xr⟩ := w x
  refine ⟨r,xr,(sinkSCC_iff_return r).mpr ?_⟩
  intro y ry
  rw [nf_star_eq nr ry]

/-- Internal conversion on the normalizing domain. -/
theorem reduction_iff (R : X → X → Prop) :
    UNR R ↔ HasSelector (NormalizingCore R) (Conv (NormalizingCore R)) := by
  have target : ∀ x, ∃ y, Conv (NormalizingCore R) x y ∧ NF (NormalizingCore R) y := by
    intro x
    obtain ⟨y,hy,r⟩ := core_wn R x
    exact ⟨y,conv_of_star r,hy⟩
  rw [unr_iff_core_cr,selector_iff_forest target,conversion_iff]
  exact ⟨fun h => ⟨h,terminal_of_wn (core_wn R)⟩,And.left⟩

def OnDomain (R : X → X → Prop) (D : X → Prop) :=
  HasSelector (fun x y : Subtype D => R x.val y.val)
    (fun x y : Subtype D => Conv R x.val y.val)

/-- Ambient conversion on the normalizing domain. -/
theorem ambient_iff (R : X → X → Prop) : UNC R ↔ OnDomain R (Normalizes R) := by
  constructor
  · intro h
    obtain ⟨S,sub,fn,eq⟩ := (reduction_iff R).mp (unr_of_unc h)
    exact ⟨S,sub,fn,fun x y => (eq x y).trans (core_conv_iff_of_unc h x y)⟩
  · rintro ⟨S,sub,fn,eq⟩ x y nx ny xy
    let a : NormalizingCarrier R := ⟨x,normalizes_of_nf nx⟩
    let b : NormalizingCarrier R := ⟨y,normalizes_of_nf ny⟩
    have na : NF S a := fun _ r => nx _ (sub r)
    have nb : NF S b := fun _ r => ny _ (sub r)
    exact congrArg Subtype.val (unc_of_cr (functional_cr fn) na nb ((eq a b).mpr xy))

/-- Ambient conversion on the larger domain of points convertible to normal forms. -/
theorem property_iff (R : X → X → Prop) : NFP R ↔ OnDomain R (ConvertsToNF R) := by
  constructor
  · intro p
    rw [← normalizes_eq_convertsToNF_of_nfp p,← ambient_iff]
    intro x y nx ny xy
    exact (nf_star_eq nx (p ny xy)).symm
  · rintro ⟨S,sub,fn,eq⟩ x r nr xr
    let a : ConvertibleCarrier R := ⟨x,r,nr,xr⟩
    let b : ConvertibleCarrier R := ⟨r,r,nr,.refl _⟩
    have nb : NF S b := fun _ st => nr _ (sub st)
    have path := nfp_of_cr (functional_cr fn) nb ((eq a b).mpr xr)
    exact star_map Subtype.val (fun {_ _} h => sub h) path

theorem domain_termination {D : X → Prop} (includeNF : ∀ x, NF R x → D x)
    (scope : ∀ x, D x → ConvertsToNF R x) {S : Subtype D → Subtype D → Prop}
    (h : Selector (fun x y => R x.val y.val) (fun x y => Conv R x.val y.val) S) : SN S := by
  apply forced_normalization h
  intro x
  obtain ⟨r,nr,xr⟩ := scope _ x.property
  exact ⟨⟨r,includeNF _ nr⟩,xr,fun _ st => nr _ st⟩

end ObservationBoundary.Meta.UniqueNormalization.ConversionForests

#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Inside
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.HasForest
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Terminal
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Directed
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.functional_cr
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.within_class
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.forest_necessary
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.trim
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Destination
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.terminal_destination
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.forest_of_destinations
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.forest_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.finite_forest_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.conversion_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.finite_confluence
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Next
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.successor_chain
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.UnitRank
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.EqualLengths
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.path_sum
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.unit_formula
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.fixed_of_unit
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.lengths_iff_fixed
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.unit_iff_fixed
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.ranks_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.least_unit
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Selector
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.HasSelector
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.forest_selector
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.forced_normalization
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.selector_iff_forest
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.terminal_of_wn
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.reduction_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.OnDomain
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.ambient_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.property_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.domain_termination
