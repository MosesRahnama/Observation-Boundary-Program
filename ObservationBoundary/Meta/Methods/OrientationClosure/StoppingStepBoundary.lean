import ObservationBoundary.Meta.Methods.OrientationClosure.AttainedPairs
import ObservationBoundary.Meta.Methods.OrientationClosure.FreePolynomialTermination
import ObservationBoundary.Meta.BoundaryObserver.FiberStepOrientation

set_option autoImplicit false

/-!
# Stopping-step fiber obstruction and three-rung spine-to-context separation

On the free-recursor term carrier `FreeTerm ν`, the counter-and-payload observer
`record t = (counterObservation t, payloadObservation t)` separates every root successor
step while merging the two ends of every root stopping step `recur(b, s, zero) → b`.

1. Every root stopping step joins a merged pair on the boundary of `record`. By
   `FiberStepOrientation.orients_no_fiberStep`, no `record`-determined measure into an
   irreflexive relation orients `RootStep`, and `recordImage record RootStep` fails
   well-foundedness.
2. Nested zero-counter recursors on the spine form a chain `tower k` inside the single
   `(0, 0)` fiber, excluding every bounded side alphabet from completing `record` into a
   natural-valued ranking of `RootStep`.
3. Adding the spine recursor count `stopCount` gives a unit-drop natural ranking `c + d`
   for `RootStep` and for `SpineStep` that ignores both the payload and the step slot.
4. On full contextual rewriting `ContextStep`, an inner stop in `recurStep` stays inside
   one fiber of `tripleRecord = (c, d, p)`, and an inner successor step in `wrapLeft`
   fixes `(c, d) = (0, 0)` while raising `p` from `1` to `2`. Meanwhile the coupled
   polynomial interpretation `(α, β) = (1, 2)` drops `4 → 2 → 0` along the three-term
   `(0, 0)`-fiber chain.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Methods.OrientationClosure.StoppingStepBoundary

open ObservationBoundary.Methods.OrientationClosure.SchemaCore
open ObservationBoundary.Methods.OrientationClosure.AttainedPairs
open ObservationBoundary.Methods.OrientationClosure.FreePolynomialTermination
open ObservationBoundary.Meta.BoundaryObserver.MergedPair
open ObservationBoundary.Meta.BoundaryObserver.FiberStepOrientation

/-- The counter-and-payload observer on free terms. -/
def record {ν : Type} (t : FreeTerm ν) : Nat × Nat :=
  (counterObservation t, payloadObservation t)

/-- Constructor-and-variable size of a free term. -/
def termSize {ν : Type} : FreeTerm ν → Nat
  | .var _ => 1
  | .zero => 1
  | .succ t => termSize t + 1
  | .wrap s t => termSize s + termSize t + 1
  | .recur b s n => termSize b + termSize s + termSize n + 1

/-- The stopping rule preserves `record`. -/
theorem stoppingStep_record_eq {ν : Type} (b s : FreeTerm ν) :
    record (.recur b s .zero) = record b := by
  show (0 + counterObservation b, payloadObservation b) =
    (counterObservation b, payloadObservation b)
  rw [Nat.zero_add]

/-- The source and target of the stopping rule are distinct terms. -/
theorem stoppingStep_ne {ν : Type} (b s : FreeTerm ν) :
    FreeTerm.recur b s .zero ≠ b := by
  intro h
  have hs := congrArg termSize h
  simp only [termSize] at hs
  omega

/-- Every root stopping instance joins a merged pair of `record`. -/
theorem stoppingStep_isMergedPair {ν : Type} (b s : FreeTerm ν) :
    IsMergedPair (record (ν := ν)) (.recur b s .zero) b :=
  ⟨stoppingStep_ne b s, stoppingStep_record_eq b s⟩

/-- Every root stopping pair belongs to `boundary record`. -/
theorem stoppingStep_in_boundary {ν : Type} (b s : FreeTerm ν) :
    (FreeTerm.recur b s .zero, b) ∈ boundary (record (ν := ν)) :=
  stoppingStep_isMergedPair b s

/-- Third canonical instance of `lem:fiber-step`: no measure determined by `(c, p)`
into an irreflexive order orients both root rules of the free recursor. -/
theorem no_record_determined_root_orients {ν A : Type}
    (M : FreeTerm ν → A) (lt : A → A → Prop) (hirr : ∀ a, ¬ lt a a)
    (hdet : Determines (record (ν := ν)) M) :
    ¬ Orients (RootStep (ν := ν)) M lt := by
  intro hor
  exact orients_no_fiberStep record M lt hirr hdet hor
    (.recur .zero .zero .zero) .zero (RootStep.recurZero .zero .zero)
    (stoppingStep_record_eq .zero .zero)

/-- The `(c, p)` record image of `RootStep` contains a self-loop at `(0, 0)` and
fails well-foundedness. -/
theorem recordImage_rootStep_not_wellFounded (ν : Type) :
    ¬ WellFounded (recordImage (record (ν := ν)) (RootStep (ν := ν))) :=
  not_wellFounded_recordImage_of_fiberStep (record (ν := ν))
    (RootStep.recurZero (.zero : FreeTerm ν) .zero)
    (stoppingStep_record_eq .zero .zero)

/-! ## Unbounded chains inside the `(0, 0)` fiber -/

/-- Spine tower of `k` zero-counter recursors. -/
def tower {ν : Type} : Nat → FreeTerm ν
  | 0 => .zero
  | k + 1 => .recur (tower k) .zero .zero

/-- Every `tower k` carries the record `(0, 0)`. -/
theorem tower_record {ν : Type} (k : Nat) :
    record (tower k : FreeTerm ν) = (0, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (stoppingStep_record_eq (tower k) .zero).trans ih

/-- `tower (k + 1)` steps at the root to `tower k`. -/
theorem tower_step {ν : Type} (k : Nat) :
    RootStep (tower (k + 1) : FreeTerm ν) (tower k) :=
  RootStep.recurZero (tower k) .zero

/-- Any natural-valued ranking of `RootStep` assigns at least `k` to `tower k`. -/
theorem ranking_ge_tower {ν : Type} (M : FreeTerm ν → Nat)
    (hM : Orients (RootStep (ν := ν)) M (· < ·)) (k : Nat) :
    k ≤ M (tower k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hstep := hM _ _ (tower_step (ν := ν) k)
    omega

/-- Upper bound for a finite table of `N` natural values. -/
theorem bounded_table (g : Nat → Nat) (N : Nat) :
    ∃ B, ∀ i, i < N → g i ≤ B := by
  induction N with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    rcases ih with ⟨B, hB⟩
    refine ⟨max B (g N), fun i hi => ?_⟩
    by_cases hlt : i < N
    · exact Nat.le_trans (hB i hlt) (Nat.le_max_left _ _)
    · have hiN : i = N := by omega
      rw [hiN]
      exact Nat.le_max_right _ _

/-- No `N`-valued side record completes `(c, p)` into a natural-valued ranking of
both root rules. -/
theorem no_bounded_side_record_root {ν : Type} (N : Nat)
    (z : FreeTerm ν → Nat) (hz : ∀ t, z t < N)
    (m : (Nat × Nat) → Nat → Nat) :
    ¬ Orients (RootStep (ν := ν)) (fun t => m (record t) (z t)) (· < ·) := by
  intro hor
  rcases bounded_table (fun i => m (0, 0) i) N with ⟨B, hB⟩
  have hge : B + 1 ≤ m (record (tower (B + 1) : FreeTerm ν)) (z (tower (B + 1))) :=
    ranking_ge_tower (fun t => m (record t) (z t)) hor (B + 1)
  have hle : m (0, 0) (z (tower (B + 1) : FreeTerm ν)) ≤ B :=
    hB (z (tower (B + 1))) (hz _)
  rw [tower_record] at hge
  omega

/-! ## Spine completion by the recursor count `stopCount` -/

/-- Number of recursor nodes along the spine (`wrap` right, `recur` base). -/
def stopCount {ν : Type} : FreeTerm ν → Nat
  | .var _ => 0
  | .zero => 0
  | .succ _ => 0
  | .wrap _ t => stopCount t
  | .recur b _ _ => stopCount b + 1

/-- Rewriting restricted to the spine (`hole`, `wrapRight`, `recurBase`). -/
inductive SpineStep {ν : Type} : FreeTerm ν → FreeTerm ν → Prop where
  | root {t u : FreeTerm ν} (h : RootStep t u) : SpineStep t u
  | wrapRight (s : FreeTerm ν) {t u : FreeTerm ν} (h : SpineStep t u) :
      SpineStep (.wrap s t) (.wrap s u)
  | recurBase (s n : FreeTerm ν) {t u : FreeTerm ν} (h : SpineStep t u) :
      SpineStep (.recur t s n) (.recur u s n)

/-- Every spine step is a contextual step. -/
theorem SpineStep.toContextStep {ν : Type} {t u : FreeTerm ν}
    (h : SpineStep t u) : ContextStep t u := by
  induction h with
  | root hr => exact rootStep_contextStep hr
  | wrapRight s _ ih => exact ih.outer (.wrapRight s .hole)
  | recurBase s n _ ih => exact ih.outer (.recurBase .hole s n)

/-- `c + d` drops by `1` at every root step. -/
theorem counter_add_stopCount_root {ν : Type} {t u : FreeTerm ν}
    (h : RootStep t u) :
    counterObservation u + stopCount u + 1 = counterObservation t + stopCount t := by
  cases h with
  | recurZero _ s =>
    show counterObservation u + stopCount u + 1 =
      (0 + counterObservation u) + (stopCount u + 1)
    omega
  | recurSucc b s n =>
    show (succPrefix n + counterObservation b) + (stopCount b + 1) + 1 =
      (succPrefix n + 1 + counterObservation b) + (stopCount b + 1)
    omega

/-- No root step stays inside a fiber of `(c, d)`. -/
theorem no_silent_root_step {ν : Type} {t u : FreeTerm ν} (h : RootStep t u) :
    (counterObservation t, stopCount t) ≠ (counterObservation u, stopCount u) := by
  intro heq
  have hdrop := counter_add_stopCount_root h
  have hc : counterObservation t = counterObservation u := congrArg Prod.fst heq
  have hd : stopCount t = stopCount u := congrArg Prod.snd heq
  omega

/-- `c + d` drops by `1` at every spine step. -/
theorem counter_add_stopCount_spine {ν : Type} {t u : FreeTerm ν}
    (h : SpineStep t u) :
    counterObservation u + stopCount u + 1 = counterObservation t + stopCount t := by
  induction h with
  | root hr => exact counter_add_stopCount_root hr
  | wrapRight _ _ ih => exact ih
  | @recurBase s n t u _ ih =>
    show (succPrefix n + counterObservation u) + (stopCount u + 1) + 1 =
      (succPrefix n + counterObservation t) + (stopCount t + 1)
    omega

/-- `c + d` orients `SpineStep` into `<`. -/
theorem spineStep_orients_sum (ν : Type) :
    Orients (SpineStep (ν := ν))
      (fun t => counterObservation t + stopCount t) (· < ·) := by
  intro t u h
  dsimp only
  have hd := counter_add_stopCount_spine h
  omega

/-! ## Three-rung contextual barrier on `(c, d, p)` and coupled escape -/

/-- Three-coordinate spine observer `(c, d, p)`. -/
def tripleRecord {ν : Type} (t : FreeTerm ν) : Nat × Nat × Nat :=
  (counterObservation t, stopCount t, payloadObservation t)

/-- Off-spine stopping source inside `recurStep`. -/
def recurStepStopLHS {ν : Type} : FreeTerm ν :=
  .recur .zero (.recur .zero .zero .zero) .zero

/-- Off-spine stopping target inside `recurStep`. -/
def recurStepStopRHS {ν : Type} : FreeTerm ν :=
  .recur .zero .zero .zero

/-- Contextual step firing `recurZero` inside the step slot. -/
theorem recurStep_stop_contextStep {ν : Type} :
    ContextStep (recurStepStopLHS : FreeTerm ν) recurStepStopRHS :=
  ContextStep.lift (.recurStep .zero .hole .zero) (RootStep.recurZero .zero .zero)

/-- `tripleRecord` is constant `(0, 1, 0)` across the `recurStep` stop. -/
theorem recurStep_stop_tripleRecord_eq {ν : Type} :
    tripleRecord (recurStepStopLHS : FreeTerm ν) = (0, 1, 0) ∧
      tripleRecord (recurStepStopRHS : FreeTerm ν) = (0, 1, 0) :=
  ⟨rfl, rfl⟩

/-- No `(c, d, p)`-determined measure into an irreflexive order orients full
contextual rewriting `ContextStep`. -/
theorem no_tripleRecord_determined_context_orients {ν A : Type}
    (M : FreeTerm ν → A) (lt : A → A → Prop) (hirr : ∀ a, ¬ lt a a)
    (hdet : Determines (tripleRecord (ν := ν)) M) :
    ¬ Orients (ContextStep (ν := ν)) M lt := by
  intro hor
  exact orients_no_fiberStep tripleRecord M lt hirr hdet hor
    recurStepStopLHS recurStepStopRHS recurStep_stop_contextStep rfl

/-- Off-spine successor source inside an emitted `wrapLeft` frame slot. -/
def wrapLeftSipLHS {ν : Type} : FreeTerm ν :=
  .wrap (.recur .zero .zero (.succ .zero)) .zero

/-- Off-spine successor target inside an emitted `wrapLeft` frame slot. -/
def wrapLeftSipRHS {ν : Type} : FreeTerm ν :=
  .wrap (.wrap .zero (.recur .zero .zero .zero)) .zero

/-- Contextual step firing `recurSucc` inside `wrapLeft`. -/
theorem wrapLeft_sip_contextStep {ν : Type} :
    ContextStep (wrapLeftSipLHS : FreeTerm ν) wrapLeftSipRHS :=
  ContextStep.lift (.wrapLeft .hole .zero) (RootStep.recurSucc .zero .zero .zero)

/-- Across the `wrapLeft` successor step, `(c, d)` stays `(0, 0)` and `p` strictly
increases from `1` to `2`. -/
theorem wrapLeft_sip_tripleRecord {ν : Type} :
    tripleRecord (wrapLeftSipLHS : FreeTerm ν) = (0, 0, 1) ∧
      tripleRecord (wrapLeftSipRHS : FreeTerm ν) = (0, 0, 2) :=
  ⟨rfl, rfl⟩

/-- Three-term `(0, 0)`-fiber chain: all three terms share `(c, p) = (0, 0)`, while
the coupled polynomial interpretation `(α, β) = (1, 2)` drops `4 → 2 → 0`. -/
theorem zeroFiberChain_records_and_coupled {ν : Type} :
    ContextStep (recurStepStopLHS : FreeTerm ν) recurStepStopRHS ∧
      RootStep (recurStepStopRHS : FreeTerm ν) .zero ∧
      record (recurStepStopLHS : FreeTerm ν) = (0, 0) ∧
      record (recurStepStopRHS : FreeTerm ν) = (0, 0) ∧
      record (.zero : FreeTerm ν) = (0, 0) ∧
      (coupledInterpretation 1 2).eval (fun _ : ν => 0) recurStepStopLHS = 4 ∧
      (coupledInterpretation 1 2).eval (fun _ : ν => 0) recurStepStopRHS = 2 ∧
      (coupledInterpretation 1 2).eval (fun _ : ν => 0) .zero = 0 :=
  ⟨recurStep_stop_contextStep, RootStep.recurZero .zero .zero,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end ObservationBoundary.Methods.OrientationClosure.StoppingStepBoundary
