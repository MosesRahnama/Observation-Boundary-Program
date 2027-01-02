import ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement
import ObservationBoundary.Meta.UniqueNormalization.ConversionForests

set_option autoImplicit false

/-!
# Length of complete reductions on the free spine

A spine step can have two different targets. The prefix of a counter is
spent one successor at a time. A final stop is spent only for a numeral.
-/
namespace ObservationBoundary.Meta.DistinctionBoundary.SpineLength
open ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap (Slot)
open ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement
open ObservationBoundary.Methods.OrientationClosure.SchemaCore
open ObservationBoundary.Methods.OrientationClosure.AttainedPairs
open ObservationBoundary.Methods.OrientationClosure.StoppingStepBoundary
open ObservationBoundary.Meta.UniqueNormalization.Normalization
open ObservationBoundary.Meta.UniqueNormalization.ConversionForests

variable {ν : Type}

def allowed (s : Slot) : Prop := s = .appR ∨ s = .recB

theorem mask_eq (ν : Type) : Red (ν := ν) allowed = SpineStep := by
  funext x y
  apply propext
  constructor
  · exact to_spine (by simp [SpineOnly,allowed])
  · intro h
    induction h with
    | root hr => exact .root hr
    | wrapRight s _ ih => exact .right s (.inl rfl) ih
    | recurBase s n _ ih => exact .base s n (.inr rfl) ih

theorem normalizer (ν : Type) : ∃ n, Realizes (SpineStep (ν := ν)) n := by
  rw [← mask_eq ν,exists_normalizer_iff_wn_cr]
  have ok := (free_iff ν allowed).mpr (by simp [Propagates,allowed])
  exact ⟨wn_of_sn (termination ν allowed), fun x y z p q => ok x y z p q⟩

def missed : FreeTerm ν → Nat
  | .zero => 0
  | .succ t => missed t
  | _ => 1

def blocked : FreeTerm ν → Nat
  | .recur b _ n => blocked b + missed n
  | .wrap _ t => blocked t
  | _ => 0

theorem blocked_step {x y : FreeTerm ν} (h : SpineStep x y) : blocked x = blocked y := by
  induction h with
  | root hr => cases hr <;> rfl
  | wrapRight _ _ ih => exact ih
  | recurBase _ n _ ih => exact congrArg (fun k => k + missed n) ih

theorem normal_residue (t : FreeTerm ν) (h : NF SpineStep t) : Weight t = blocked t := by
  induction t with
  | var | zero | succ => rfl
  | wrap s t _ ih =>
    exact ih (fun _ r => h _ (.wrapRight s r))
  | recur b s n ih _ _ =>
    have baseeq := ih (fun _ r => h _ (.recurBase s n r))
    unfold Weight at baseeq ⊢
    cases n with
    | zero => exact (h _ (.root (.recurZero b s))).elim
    | succ n => exact (h _ (.root (.recurSucc b s n))).elim
    | _ =>
      simp only [counterObservation, stopCount, succPrefix, blocked, missed]
      omega

theorem weight_unit (ν : Type) : UnitRank (SpineStep (ν := ν)) Weight :=
  fun _ _ h => (counter_add_stopCount_spine h).symm

theorem complete_length {x y : FreeTerm ν} {k : Nat}
    (p : PathLen SpineStep k x y) (h : NF SpineStep y) : Weight x = blocked x + k := by
  have inv := star_invariant blocked (fun _ _ r => blocked_step r) p.toStar
  rw [path_sum (weight_unit ν) p,normal_residue y h,inv]

theorem shortest (ν : Type) {n : FreeTerm ν → FreeTerm ν} (real : Realizes SpineStep n) :
    ShortestRel SpineStep n = SpineStep ∧
      ∀ x, Weight x = blocked x + RootDistance SpineStep n x := by
  refine ⟨fixed_of_unit real (weight_unit ν), ?_⟩
  intro x
  exact complete_length (rootDistance_spec (real.reaches x)) (real.normal x)

theorem length_iff {x y : FreeTerm ν} {k : Nat}
    (p : PathLen SpineStep k x y) (h : NF SpineStep y) :
    k = Weight x ↔ blocked x = 0 := by
  have eq := complete_length p h
  omega

def numeral (ν : Type) : Nat → FreeTerm ν
  | 0 => .zero
  | k+1 => .succ (numeral ν k)

theorem missed_zero_iff (t : FreeTerm ν) : missed t = 0 ↔ ∃ k, t = numeral ν k := by
  constructor
  · induction t with
    | zero => exact fun _ => ⟨0,rfl⟩
    | succ t ih =>
      intro h
      obtain ⟨k,hk⟩ := ih h
      exact ⟨k+1,congrArg FreeTerm.succ hk⟩
    | _ => simp [missed]
  · rintro ⟨k,rfl⟩
    induction k with
    | zero => rfl
    | succ _ ih => exact ih

def NumeralSpine : FreeTerm ν → Prop
  | .recur b _ n => NumeralSpine b ∧ ∃ k, n = numeral ν k
  | .wrap _ r => NumeralSpine r
  | _ => True

theorem blocked_iff (t : FreeTerm ν) : blocked t = 0 ↔ NumeralSpine t := by
  induction t with
  | recur b s n ib _ _ =>
    simp only [blocked,NumeralSpine,Nat.add_eq_zero,ib,missed_zero_iff]
  | wrap _ _ _ ih => exact ih
  | _ => simp [blocked,NumeralSpine]

theorem complete_iff_numerals {x y : FreeTerm ν} {k : Nat}
    (p : PathLen SpineStep k x y) (h : NF SpineStep y) :
    k = Weight x ↔ NumeralSpine x :=
  (length_iff p h).trans (blocked_iff x)

theorem branching (ν : Type) :
    ∃ x y z : FreeTerm ν, SpineStep x y ∧ SpineStep x z ∧ y ≠ z := by
  let s : FreeTerm ν := .succ .zero
  refine ⟨.recur (inner ν) s .zero,inner ν,.recur .zero s .zero,
    .root (.recurZero _ _),.recurBase _ _ (.root (.recurZero _ _)),?_⟩
  simp [ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.inner,s]

def frozen (ν : Type) : Nat → FreeTerm ν
  | 0 => .zero
  | k+1 => .recur (frozen ν k) .zero (.wrap .zero .zero)

theorem arbitrary_residue (ν : Type) (k : Nat) :
    NF SpineStep (frozen ν k) ∧ Weight (frozen ν k) = k := by
  induction k with
  | zero =>
    refine ⟨?_, rfl⟩
    intro y step
    change SpineStep .zero y at step
    cases step with | root r => cases r
  | succ k ih =>
    constructor
    · intro y step
      rw [frozen] at step
      cases step with
      | root r => cases r
      | recurBase _ _ r => exact ih.1 _ r
    · have eq := ih.2
      unfold Weight at *
      simp only [frozen,counterObservation,succPrefix,stopCount]
      omega

/-- A counter can reduce to zero on its own and still be frozen inside a call. -/
theorem inner_counter_obstruction (ν : Type) :
    ∃ b s n : FreeTerm ν, RootStep n .zero ∧ NF SpineStep (.recur b s n) ∧
      Weight (.recur b s n) = 1 := by
  refine ⟨.zero,.zero,inner ν,.recurZero _ _,?_,rfl⟩
  intro y st
  cases st with
  | root r => cases r
  | recurBase _ _ r => cases r with | root step => cases step

end ObservationBoundary.Meta.DistinctionBoundary.SpineLength

#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.allowed
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.mask_eq
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.normalizer
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.missed
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.blocked
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.blocked_step
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.normal_residue
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.weight_unit
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.complete_length
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.shortest
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.length_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.numeral
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.missed_zero_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.NumeralSpine
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.blocked_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.complete_iff_numerals
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.branching
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.frozen
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.arbitrary_residue
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.inner_counter_obstruction
