import ObservationBoundary.Meta.UniqueNormalization.RigidConsistentProjection

set_option autoImplicit false

/-!
# Convertible instances of two positions in left sides

Two rules of a system without overlaps of infinite terms have left sides with proper subterms `p`
and `q`. Instances of `p` and `q` are convertible, and the two patterns have no common infinite
instance. Two new rules with a new head symbol read `p` and `q` and return two different constants.
The larger system has no overlaps of infinite terms, and the conversion joins the two constants.
So a positive answer to the open problem forces a common infinite instance of `p` and `q`.

* `distinct_of_apart`: the larger system and its two constants.
* `not_allUnique_of_apart`: such a pair of positions refutes the positive answer.
* `unifiable_of_conv`: under the positive answer the two patterns have a common infinite instance.
* `rigid_same_head`: under the positive answer two convertible rigid terms of a support have the
  same head symbol and the same number of arguments.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.RigidPatternConverse

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting
open ObservationBoundary.Meta.UniqueNormalization.RigidObservations

universe u v
variable {σ : Type u} {ν : Type v}

theorem first_argument {f g : σ} {a b : Term σ ν} {xs ys : List (Term σ ν)}
    (h : OmegaUnifiable (.app f (a :: xs)) (.app g (b :: ys))) : OmegaUnifiable a b := by
  obtain ⟨E, hE, hst⟩ := h
  unfold leftCopy rightCopy at hst
  simp only [Term.mapVar_app, Term.mapVarList_cons] at hst
  cases hE.args_forall₂ hst with
  | cons hab _ => exact ⟨E, hE, hab⟩

theorem same_head {f g : σ} {xs ys : List (Term σ ν)}
    (h : OmegaUnifiable (.app f xs) (.app g ys)) : f = g ∧ xs.length = ys.length := by
  refine ⟨root_eq_of_omegaUnifiable h, ?_⟩
  obtain ⟨E, hE, hst⟩ := h
  unfold leftCopy rightCopy at hst
  simp only [Term.mapVar_app, Term.mapVarList_eq_map] at hst
  simpa using (hE.args_forall₂ hst).length_eq

theorem protected_position {R : TRS σ ν} (no : NonOmegaOverlapping R) {r : Rule σ ν}
    (hr : r ∈ R) {p : Term σ ν} (hp : ProperSubterm p r.lhs) : Protected R [p] := by
  intro a ha q sub app s hs uni
  obtain rfl := List.mem_singleton.mp ha
  have eq := (no r hr s hs q (sub.trans (Subterm.of_properSubterm hp)) app uni).2
  have lt := lt_of_le_of_lt sub.size_le hp.size_lt
  rw [eq] at lt
  exact Nat.lt_irrefl _ lt

/-- Two rules with a new head symbol read the two patterns and return two different constants. -/
theorem distinct_of_apart {R : TRS σ ν} (no : NonOmegaOverlapping R) (hv : Legal R)
    {r s : Rule σ ν} (hr : r ∈ R) (hs : s ∈ R) {p q : Term σ ν}
    (hp : ProperSubterm p r.lhs) (hq : ProperSubterm q s.lhs) {a b : Subst σ ν}
    (c : conv R (Subst.apply a p) (Subst.apply b q)) (apart : ¬ OmegaUnifiable p q) :
    ∃ L, NonOmegaOverlapping (extend R L) ∧ Legal (extend R L) ∧
      DistinctConstants (extend R L) := by
  obtain ⟨f, _, _⟩ := Rule.lhs_app r
  let L : Bool → List (Term σ ν) := fun i => if i then [q] else [p]
  have sep : Apart f L := by
    intro i j h
    cases i <;> cases j
    · rfl
    · exact (apart (first_argument h)).elim
    · exact (apart (first_argument h).symm).elim
    · rfl
  have prot : ∀ i, Protected R (L i) := by
    intro i
    cases i
    · exact protected_position no hr hp
    · exact protected_position no hs hq
  exact ⟨L, no_overlap no f L prot sep, legal hv L,
    .inr (some false), .inr (some true), (by intro e; cases e),
    output_normal R L false, output_normal R L true,
    output_conversion L a b (.cons c .nil)⟩

/-- Convertible instances of two positions without a common infinite instance refute the positive
answer to the open problem. -/
theorem not_allUnique_of_apart {R : TRS σ Nat} (no : NonOmegaOverlapping R) (hv : Legal R)
    {r s : Rule σ Nat} (hr : r ∈ R) (hs : s ∈ R) {p q : Term σ Nat}
    (hp : ProperSubterm p r.lhs) (hq : ProperSubterm q s.lhs) {a b : Subst σ Nat}
    (c : conv R (Subst.apply a p) (Subst.apply b q)) (apart : ¬ OmegaUnifiable p q) :
    ¬ AllUnique Nat Nat := by
  intro all
  obtain ⟨L, no', hv', d⟩ := distinct_of_apart no hv hr hs hp hq c apart
  obtain ⟨T, ts, w⟩ := numbered no' hv' d
  exact refutes w (all T w.1 w.2.1)

/-- Under the positive answer convertible instances of two positions come from patterns with a
common infinite instance. -/
theorem unifiable_of_conv (all : AllUnique Nat Nat) {R : TRS σ Nat}
    (no : NonOmegaOverlapping R) (hv : Legal R)
    {r s : Rule σ Nat} (hr : r ∈ R) (hs : s ∈ R) {p q : Term σ Nat}
    (hp : ProperSubterm p r.lhs) (hq : ProperSubterm q s.lhs) {a b : Subst σ Nat}
    (c : conv R (Subst.apply a p) (Subst.apply b q)) : OmegaUnifiable p q := by
  by_contra apart
  exact not_allUnique_of_apart no hv hr hs hp hq c apart all

theorem conv_of_support {R G : Rules} (sup : Support R G) {x y : T} (c : conv G x y) :
    conv R x y :=
  Relation.ReflTransGen.mono (fun _ _ e => e.imp (include_step sup) (include_step sup)) c

/-- Under the positive answer two convertible rigid terms of a support have the same head symbol
and the same number of arguments. -/
theorem rigid_same_head (all : AllUnique Nat Nat) {R G : Rules}
    (no : NonOmegaOverlapping R) (hv : Legal R) (sup : Support R G) {x y : T}
    (hx : Rigid R G x) (hy : Rigid R G y) (c : conv G x y) :
    ∃ f xs ys, x = .app f xs ∧ y = .app f ys ∧ xs.length = ys.length := by
  obtain ⟨r, hr, a, _, _, _, p, hp, ap, rfl⟩ := hx
  obtain ⟨s, hs, b, _, _, _, q, hq, aq, rfl⟩ := hy
  have u := unifiable_of_conv all no hv hr hs hp hq (conv_of_support sup c)
  cases p with
  | var _ => simp at ap
  | app f ps =>
    cases q with
    | var _ => simp at aq
    | app g qs =>
      obtain ⟨rfl, len⟩ := same_head u
      refine ⟨f, ps.map (Subst.apply a), qs.map (Subst.apply b), ?_, ?_, by simpa using len⟩
      · rw [Subst.apply_app, Subst.applyList_eq_map]
      · rw [Subst.apply_app, Subst.applyList_eq_map]

end ObservationBoundary.Meta.UniqueNormalization.RigidPatternConverse
