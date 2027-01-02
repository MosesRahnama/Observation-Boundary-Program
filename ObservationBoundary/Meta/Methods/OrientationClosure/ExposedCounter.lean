import ObservationBoundary.Meta.Methods.OrientationClosure.LinearCallComparison

import ObservationBoundary.Meta.Methods.OrientationClosure.NewCallCriterion

set_option autoImplicit false

/-!
# The least counter compatible with all intermediate reductions

The maximum exposed prefix has a structural algorithm. A call exposes
its base argument precisely on the branch that can reach a zero counter.
The algorithm uses no termination oracle or enumeration of reductions.
-/
namespace ObservationBoundary.Methods.OrientationClosure.ExposedCounter
open ObservationBoundary.Methods.OrientationClosure.SchemaCore
open ObservationBoundary.Methods.OrientationClosure.AttainedPairs
open ObservationBoundary.Methods.OrientationClosure.OrientationBoundaryObject
open ObservationBoundary.Methods.OrientationClosure.LinearCallComparison
open ObservationBoundary.Meta.BoundaryGeneral.DirectMeasureGrammarClosure
open Relation

variable {ν : Type}

def vanishes : FreeTerm ν → Bool
  | .zero => true
  | .recur b _ n => vanishes n && vanishes b
  | _ => false

def exposed : FreeTerm ν → Nat
  | .succ t => exposed t + 1
  | .recur b _ n => if vanishes n then exposed b else 0
  | _ => 0

def Admissible (r : FreeTerm ν → Nat) : Prop :=
  (∀ ⦃t u⦄, ContextStep t u → r u ≤ r t) ∧ (∀ t, r t < r (.succ t))

def Calibrated (r : FreeTerm ν → Nat) : Prop :=
  Admissible r ∧ r .zero = 0 ∧ ∀ t, r (.succ t) = r t + 1

theorem preserve {t u : FreeTerm ν} (step : ContextStep t u) :
    (vanishes u = true → vanishes t = true) ∧ exposed u ≤ exposed t := by
  cases step with
  | @lift C t u h =>
    induction C with
    | hole =>
      cases h with
      | recurZero b s => simp [vanishes, exposed]
      | recurSucc b s n => simp [vanishes, exposed]
    | succ _ ih => exact ⟨fun h => h, Nat.succ_le_succ ih.2⟩
    | wrapLeft | wrapRight | recurStep => exact ⟨fun h => h, le_rfl⟩
    | recurBase C s n ih =>
      simp only [FreeContext.plug, vanishes, exposed, Bool.and_eq_true]
      refine ⟨fun h => ⟨h.1, ih.1 h.2⟩, ?_⟩
      split
      · exact ih.2
      · exact le_rfl
    | recurCounter b s C ih =>
      simp only [FreeContext.plug, vanishes, exposed, Bool.and_eq_true]
      refine ⟨fun h => ⟨ih.1 h.1, h.2⟩, ?_⟩
      split
      next yes => rw [if_pos (ih.1 yes)]
      next => exact Nat.zero_le _

theorem calibrated (ν : Type) : Calibrated (exposed (ν := ν)) :=
  ⟨⟨fun _ _ h => (preserve h).2, fun _ => Nat.lt_succ_self _⟩, rfl, fun _ => rfl⟩

theorem lift {t u : FreeTerm ν} (p : ReflTransGen ContextStep t u) (C : FreeContext ν) :
    ReflTransGen ContextStep (C.plug t) (C.plug u) :=
  ReflTransGen.lift C.plug (fun _ _ st => st.outer C) p

theorem vanishes_iff (t : FreeTerm ν) :
    vanishes t = true ↔ ReflTransGen ContextStep t .zero := by
  constructor
  · induction t with
    | var | succ | wrap => simp [vanishes]
    | zero => exact fun _ => .refl
    | recur b s n ib _ inn =>
      simp only [vanishes, Bool.and_eq_true]
      rintro ⟨hn,hb⟩
      exact (lift (inn hn) (.recurCounter b s .hole)).trans
        (.head (rootStep_contextStep (.recurZero b s)) (ib hb))
  · suffices aux : ∀ u, ReflTransGen ContextStep t u → vanishes u = true → vanishes t = true
      from fun h => aux _ h rfl
    intro u h
    induction h with
    | refl => exact id
    | tail _ step ih => exact fun hu => ih ((preserve step).1 hu)

theorem attained (t : FreeTerm ν) :
    ∃ u, ReflTransGen ContextStep t u ∧ succPrefix u = exposed t := by
  induction t with
  | var | zero | wrap => exact ⟨_, .refl, rfl⟩
  | succ t ih =>
    obtain ⟨u,h,eq⟩ := ih
    exact ⟨.succ u, lift h (.succ .hole), congrArg Nat.succ eq⟩
  | recur b s n ib _ _ =>
    by_cases hz : vanishes n = true
    · obtain ⟨u,h,eq⟩ := ib
      refine ⟨u, (lift ((vanishes_iff n).mp hz) (.recurCounter b s .hole)).trans
        (.head (rootStep_contextStep (.recurZero b s)) h), ?_⟩
      simpa only [exposed, if_pos hz] using eq
    · exact ⟨_, .refl, by simp [succPrefix, exposed, hz]⟩

theorem weak_path {r : FreeTerm ν → Nat} (hr : Admissible r)
    {t u} (p : ReflTransGen ContextStep t u) : r u ≤ r t := by
  induction p with
  | refl => exact le_rfl
  | tail _ step ih => exact (hr.1 step).trans ih

theorem prefix_bound {r : FreeTerm ν → Nat} (hr : Admissible r)
    (t : FreeTerm ν) : succPrefix t ≤ r t := by
  induction t with
  | succ t ih => exact lt_of_le_of_lt ih (hr.2 t)
  | _ => exact Nat.zero_le _

theorem maximum_prefix (t : FreeTerm ν) :
    IsGreatest {k | ∃ u, ReflTransGen ContextStep t u ∧ succPrefix u = k} (exposed t) := by
  refine ⟨attained t, ?_⟩
  rintro k ⟨u,h,rfl⟩
  exact (prefix_bound (calibrated ν).1 u).trans (weak_path (calibrated ν).1 h)

theorem least_counter (ν : Type) :
    IsLeast {r : FreeTerm ν → Nat | Admissible r} exposed := by
  refine ⟨(calibrated ν).1, ?_⟩
  intro r hr t
  obtain ⟨u,h,eq⟩ := attained t
  rw [← eq]
  exact (prefix_bound hr u).trans (weak_path hr h)

theorem improves_linear (ν : Type) :
    (∀ t : FreeTerm ν, exposed t ≤ linear t) ∧
    (∀ k, ∃ t : FreeTerm ν, exposed t = 0 ∧ linear t = k) := by
  constructor
  · have hl : Admissible (linear (ν := ν)) :=
      ⟨fun _ _ h => linear_context h, fun _ => Nat.lt_succ_self _⟩
    exact (least_counter ν).2 hl
  · intro k
    have aux : ∃ n : FreeTerm ν, linear n = k := by
      induction k with
      | zero => exact ⟨.zero, rfl⟩
      | succ k ih =>
        obtain ⟨t, ht⟩ := ih
        exact ⟨.succ t, congrArg Nat.succ ht⟩
    obtain ⟨n,hn⟩ := aux
    exact ⟨.recur .zero .zero n, by simp [exposed], by simp [linear, hn]⟩

def Linked (r : FreeTerm ν → Nat) (e : MeasureExpr) :=
  ∀ t u, ReflTransGen ContextStep t u → ∀ p q : Nat, e.eval (r u) q < e.eval (r (.succ t)) p

theorem linked_of_admissible {r : FreeTerm ν → Nat} {e : MeasureExpr}
    (hr : Admissible r) (he : e ∈ orienters ν) : Linked r e := by
  intro t u h p q
  have lt := decoder_strict he (lt_of_le_of_lt (weak_path hr h) (hr.2 t))
  rw [orientationBoundary_eq] at he
  change PayloadBlind e.eval ∧ CounterStrict e.eval at he
  rw [he.1 _ q 0, he.1 _ p 0]
  exact lt

theorem calibrated_iff {r : FreeTerm ν → Nat} (hr : Calibrated r) (e : MeasureExpr) :
    e ∈ orienters ν ↔ Linked r e := by
  refine ⟨linked_of_admissible hr.1, ?_⟩
  intro h b s n
  have onto (k : Nat) : ∃ a, r a = k := by
    induction k with
    | zero => exact ⟨.zero, hr.2.1⟩
    | succ k ih =>
      obtain ⟨a,ha⟩ := ih
      exact ⟨.succ a, by rw [hr.2.2, ha]⟩
  obtain ⟨a,ha⟩ := onto (counterObservation (.wrap s (.recur b s n)))
  have d := h a a .refl (payloadObservation (.recur b s (.succ n)))
    (payloadObservation (.wrap s (.recur b s n)))
  rw [hr.2.2,ha,← (successor_profile b s n).1] at d
  exact d

theorem all_admissible_iff (ν : Type) (e : MeasureExpr) :
    e ∈ orienters ν ↔ ∀ r : FreeTerm ν → Nat, Admissible r → Linked r e :=
  ⟨fun he _ hr => linked_of_admissible hr he,
   fun h => (calibrated_iff (calibrated ν) e).mpr (h _ (calibrated ν).1)⟩

theorem terminates_with_any {r : FreeTerm ν → Nat} {e : MeasureExpr}
    (hr : Admissible r) (he : e ∈ orienters ν) :
    WellFounded (fun u t : FreeTerm ν => ContextStep t u) :=
  termination_of_marked_rank (fun t => e.eval (r t) 0)
    (fun h => (decoder_strict he).monotone (hr.1 h))
    (fun t => decoder_strict he (hr.2 t))

theorem termination_is_not_membership (ν : Type) (k : Nat) :
    WellFounded (fun u t : FreeTerm ν => ContextStep t u) ∧
    MeasureExpr.const k ∉ orienters ν :=
  ⟨terminates_with_any (calibrated ν).1 (counter_mem_orienters ν), const_not_mem_orienters ν k⟩

/-- A shifted scale skips a tie at zero. Strictness alone cannot replace calibration
in the assertion about one fixed scale. -/
theorem shifted_counterexample (ν : Type) :
    ∃ (r : FreeTerm ν → Nat) (e : MeasureExpr), Admissible r ∧ Linked r e ∧ e ∉ orienters ν := by
  let r : FreeTerm ν → Nat := fun t => exposed t + 1
  let e : MeasureExpr := .max .counter (.const 1)
  have hr : Admissible r := ⟨fun _ _ h => Nat.succ_le_succ (preserve h).2,
    fun t => Nat.lt_succ_self _⟩
  refine ⟨r, e, hr, ?_, ?_⟩
  · intro t u h p q
    have l : r u < r (.succ t) := lt_of_le_of_lt (weak_path hr h) (hr.2 t)
    change max (exposed u + 1) 1 < max (exposed (.succ t) + 1) 1
    unfold r at l
    omega
  · intro he
    have bad := decoder_strict he (Nat.zero_lt_one)
    exact Nat.lt_irrefl 1 bad

theorem decoder_ge (e : MeasureExpr) (h : e ∈ orienters ν) (k p : Nat) :
    k ≤ e.eval k p := by
  rw [orientationBoundary_eq] at h
  change PayloadBlind e.eval ∧ CounterStrict e.eval at h
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact lt_of_le_of_lt ih (h.2 k p)

theorem minimal_marked (ν : Type) :
    IsLeast {g : FreeTerm ν → Nat | ∃ (e : MeasureExpr) (r : FreeTerm ν → Nat),
      e ∈ orienters ν ∧ Admissible r ∧ g = (fun t => e.eval (r t) 0)} exposed := by
  refine ⟨⟨.counter, exposed, counter_mem_orienters ν, (calibrated ν).1, rfl⟩, ?_⟩
  rintro g ⟨e,r,he,hr,rfl⟩ t
  exact ((least_counter ν).2 hr t).trans (decoder_ge e he (r t) 0)

open ObservationBoundary.Methods.OrientationClosure.NewCallCriterion

def ComparesCalls (r : FreeTerm ν → Nat) (e : MeasureExpr) :=
  ∀ a b c x y z : FreeTerm ν, Link (original ν) (.recur a b c) (.recur x y z) →
    ∀ p q : Nat, e.eval (r z) q < e.eval (r c) p

theorem compares_calls {r : FreeTerm ν → Nat} {e : MeasureExpr}
    (hr : Admissible r) (he : e ∈ orienters ν) : ComparesCalls r e := by
  intro a b c x y z link p q
  have down := weak_path hr (original_shape link).2.2
  have lt := decoder_strict he ((hr.2 z).trans_le down)
  rw [orientationBoundary_eq] at he
  change PayloadBlind e.eval ∧ CounterStrict e.eval at he
  rw [he.1 _ q 0, he.1 _ p 0]
  exact lt

theorem calls_iff {r : FreeTerm ν → Nat} (hr : Calibrated r) (e : MeasureExpr) :
    e ∈ orienters ν ↔ ComparesCalls r e := by
  refine ⟨compares_calls hr.1, ?_⟩
  intro hc
  apply (calibrated_iff hr e).mpr
  intro t u h p q
  have start : ReflTransGen ContextStep (.succ t) (.succ u) := lift h (.succ .hole)
  exact hc .zero .zero _ .zero .zero u (original_link .refl .refl start) p q

theorem new_call_rank (ν : Type) (e : MeasureExpr) :
    e ∈ orienters ν ↔ ∀ r : FreeTerm ν → Nat, Admissible r → ComparesCalls r e :=
  ⟨fun he _ hr => compares_calls hr he,
   fun h => (calls_iff (calibrated ν) e).mpr (h _ (calibrated ν).1)⟩

def cost (r : FreeTerm ν → Nat) (e : MeasureExpr) : FreeTerm ν → Nat
  | .recur _ _ n => e.eval (r n) 0
  | _ => 0

theorem termination_via_new_calls {r : FreeTerm ν → Nat} {e : MeasureExpr}
    (hr : Admissible r) (he : e ∈ orienters ν) :
    WellFounded (Back (ContextStep (ν := ν))) := by
  apply (original_iff ν).mpr
  apply Subrelation.wf _ (measure (cost r e)).wf
  intro t u step
  change Link (original ν) u t at step
  change cost r e t < cost r e u
  cases step with
  | make pa pb pc rule occ fresh =>
    exact compares_calls hr he _ _ _ _ _ _ (.make pa pb pc rule occ fresh) 0 0

end ObservationBoundary.Methods.OrientationClosure.ExposedCounter

#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.vanishes
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.exposed
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.Admissible
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.Calibrated
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.preserve
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.calibrated
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.lift
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.vanishes_iff
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.attained
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.weak_path
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.prefix_bound
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.maximum_prefix
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.least_counter
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.improves_linear
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.Linked
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.linked_of_admissible
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.calibrated_iff
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.all_admissible_iff
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.terminates_with_any
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.termination_is_not_membership
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.shifted_counterexample
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.decoder_ge
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.minimal_marked
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.ComparesCalls
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.compares_calls
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.calls_iff
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.new_call_rank
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.cost
#print axioms ObservationBoundary.Methods.OrientationClosure.ExposedCounter.termination_via_new_calls
