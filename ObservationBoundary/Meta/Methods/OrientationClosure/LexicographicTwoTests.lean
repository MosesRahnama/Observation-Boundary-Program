import ObservationBoundary.Meta.Methods.OrientationClosure.AttainedPairs
import ObservationBoundary.Meta.Methods.OrientationClosure.ExposedCounter
import ObservationBoundary.Meta.Methods.OrientationClosure.ScalarGrammarDecision
import ObservationBoundary.Meta.Methods.OrientationClosure.VectorComparison

set_option autoImplicit false

/-!
# Two comparisons for the whole finite lexicographic grammar

The same increment works at counter zero and one. Its value depends on the
vector. The result uses the existing prefix-equality order VecLexLt.
-/
namespace ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests

open ObservationBoundary.Meta.BoundaryGeneral.DirectMeasureGrammarClosure
open ObservationBoundary.Meta.BoundaryGeneral.VectorGrammarClosure
open ObservationBoundary.StepDuplicating.StepDuplicatingSchema
open ObservationBoundary.Methods.OrientationClosure.ScalarGrammarDecision

variable {d : Nat}

def freezeZero : MeasureExpr → MeasureExpr
  | .counter => .const 0
  | .payload => .payload
  | .const k => .const k
  | .add a b => .add (freezeZero a) (freezeZero b)
  | .mul a b => .mul (freezeZero a) (freezeZero b)
  | .max a b => .max (freezeZero a) (freezeZero b)
  | .smul k a => .smul k (freezeZero a)

theorem freeze_eval (e : MeasureExpr) (p : Nat) :
    (freezeZero e).eval 1 p = e.eval 0 p := by
  induction e <;> simp_all only [freezeZero, MeasureExpr.eval]

theorem blind_of_small (e : MeasureExpr) (K : Nat) (pos : 1 ≤ K) (h : e.eval 1 K < K) :
    PayloadBlind e.eval := by
  cases hr : readsPayload? e with
  | false => exact readsPayload?_false_payloadBlind e hr
  | true => exact False.elim ((Nat.not_le_of_lt h) (readsPayload?_true_lower_bound e hr K pos))

theorem zero_of_small (e : MeasureExpr) (K : Nat) (pos : 1 ≤ K) (h : e.eval 0 K < K)
    (p : Nat) : e.eval 0 p = e.eval 0 K := by
  have hb := blind_of_small (freezeZero e) K pos (by rwa [freeze_eval])
  simpa only [freeze_eval] using hb 1 p K

theorem lex_of_prefix {u v : Fin (d+1) → Nat} (i : Fin (d+1))
    (h : ∀ j, j ≤ i → u j ≤ v j) (hi : u i < v i) : VecLexLt u v := by
  let s := Finset.univ.filter (fun j => j ≤ i ∧ u j < v j)
  have mem (j) : j ∈ s ↔ j ≤ i ∧ u j < v j := by simp [s]
  have ne : s.Nonempty := ⟨i, (mem _).mpr ⟨le_rfl, hi⟩⟩
  let k := s.min' ne
  obtain ⟨hki,hk⟩ := (mem k).mp (Finset.min'_mem _ _)
  refine ⟨k, ?_, hk⟩
  intro j hj
  have hji : j ≤ i := hj.le.trans hki
  refine le_antisymm (h j hji) (le_of_not_gt ?_)
  intro lt
  exact (not_le_of_gt hj) (Finset.min'_le _ _ ((mem _).mpr ⟨hji,lt⟩))

theorem prefix_at {u v : Fin (d+1) → Nat} (h : VecLexLt u v) :
    ∃ i, (∀ j, j ≤ i → u j ≤ v j) ∧ u i < v i := by
  obtain ⟨i,eq,lt⟩ := h
  refine ⟨i, ?_, lt⟩
  intro j hj
  rcases hj.eq_or_lt with rfl | l
  · exact lt.le
  · exact (eq _ l).le

def bound (M : VecMeasure (d+1)) : Nat :=
  (Finset.univ.sup fun i => (M i).eval 2 0) + 1

theorem bound_pos (M : VecMeasure (d+1)) : 1 ≤ bound M := Nat.succ_pos _

theorem below (M : VecMeasure (d+1)) (j : Fin (d+1)) : (M j).eval 2 0 < bound M :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (M i).eval 2 0) (Finset.mem_univ j))

def Test (M : VecMeasure (d+1)) (c K : Nat) : Prop :=
  VecLexLt (M.eval c K) (M.eval (c+1) 0)

theorem at_zero (M : VecMeasure (d+1)) (K : Nat)
    (large : ∀ j, (M j).eval 1 0 < K) (h : Test M 0 K) (p L : Nat) :
    VecLexLt (M.eval 0 (p+L)) (M.eval 1 p) := by
  obtain ⟨i,pre,lt⟩ := prefix_at h
  have pos : 1 ≤ K := Nat.zero_lt_of_lt (large i)
  have eq (j) (le : j ≤ i) := zero_of_small (M j) K pos
    ((pre j le).trans_lt (large j)) (p+L)
  apply lex_of_prefix i
  · intro j le
    change (M j).eval 0 (p+L) ≤ (M j).eval 1 p
    rw [eq j le]
    exact (pre _ le).trans (eval_payloadMonotone (M j) 1 0 p (Nat.zero_le _))
  · change (M i).eval 0 (p+L) < (M i).eval 1 p
    rw [eq i le_rfl]
    exact lt.trans_le (eval_payloadMonotone (M i) 1 0 p (Nat.zero_le _))

theorem later_strict (e : MeasureExpr) (first : e.eval 1 0 < e.eval 2 0) (n : Nat) :
    e.eval (n+1) 0 < e.eval (n+2) 0 := by
  induction n with
  | zero => exact first
  | succ n ih =>
    have h := eval_counterStepConvex e 0 (n+1)
    have push : ∀ a b c : Nat, a < b → b + b ≤ a + c → b < c := by
      intro a b c h₁ h₂
      omega
    exact push _ _ _ ih h

theorem at_positive (M : VecMeasure (d+1)) (K : Nat)
    (large : ∀ j, (M j).eval 2 0 < K) (h : Test M 1 K) (n p L : Nat) :
    VecLexLt (M.eval (n+1) (p+L)) (M.eval (n+2) p) := by
  obtain ⟨i,pre,lt⟩ := prefix_at h
  have pos : 1 ≤ K := Nat.zero_lt_of_lt (large i)
  have blind (j) (le : j ≤ i) := blind_of_small (M j) K pos
    ((pre j le).trans_lt (large j))
  apply lex_of_prefix i
  · intro j le
    change (M j).eval (n+1) (p+L) ≤ (M j).eval (n+2) p
    rw [blind j le (n+1) (p+L) p]
    exact eval_counterMonotone _ _ _
  · change (M i).eval (n+1) (p+L) < (M i).eval (n+2) p
    have hb := blind i le_rfl
    rw [hb (n+1) (p+L) 0, hb (n+2) p 0]
    apply later_strict
    rw [hb 1 0 K]
    exact lt

theorem two_tests (M : VecMeasure (d+1)) :
    VecOrients M (@VecLexLt d) ↔ Test M 0 (bound M) ∧ Test M 1 (bound M) := by
  constructor
  · intro h
    have pick (c) := h c 0 (bound M) (bound_pos M)
    simp only [Nat.zero_add] at pick
    exact ⟨pick 0,pick 1⟩
  · rintro ⟨hz,hp⟩ c p L _
    cases c with
    | zero => exact at_zero M _ (fun j => (eval_counterMonotone _ _ 1).trans_lt (below M j)) hz p L
    | succ n => exact at_positive M _ (below M) hp n p L

instance instDecidableTest (M : VecMeasure (d+1)) (c K : Nat) : Decidable (Test M c K) := by
  unfold Test VecLexLt
  infer_instance

def accepts (M : VecMeasure (d+1)) : Bool :=
  decide (Test M 0 (bound M) ∧ Test M 1 (bound M))

theorem accepts_iff (M : VecMeasure (d+1)) :
    accepts M = true ↔ VecOrients M (@VecLexLt d) := by
  rw [two_tests]
  exact decide_eq_true_iff

def plateau : MeasureExpr := .max (.const 1) .counter

def mixed : MeasureExpr := .mul .counter (.add .payload (.const 1))

def exampleVector : VecMeasure 2 := fun i => if i.val = 0 then plateau else mixed

theorem active_secondary :
    VecOrients exampleVector (@VecLexLt 1) ∧
    (∀ p L, plateau.eval 0 (p+L) = plateau.eval 1 p ∧ mixed.eval 0 (p+L) < mixed.eval 1 p) ∧
    ¬ PayloadBlind mixed.eval := by
  constructor
  · intro c p L _
    cases c with
    | zero =>
      refine ⟨⟨1,by decide⟩, ?_, ?_⟩
      · intro j hj
        have hz : j.val = 0 := by omega
        simp [exampleVector, VecMeasure.eval, hz, plateau, MeasureExpr.eval]
      · simp [exampleVector, VecMeasure.eval, mixed, MeasureExpr.eval]
    | succ c =>
      refine ⟨⟨0,by decide⟩, ?_, ?_⟩
      · intro j hj; exact False.elim (Nat.not_lt_zero j.val hj)
      · simp [exampleVector, VecMeasure.eval, plateau, MeasureExpr.eval]
  · constructor
    · intro p L
      simp [plateau, mixed, MeasureExpr.eval]
    · intro h
      have eq := h 1 0 1
      simp [mixed, MeasureExpr.eval] at eq

def one (e : MeasureExpr) : VecMeasure 1 := fun _ => e

theorem one_test (e : MeasureExpr) (c K : Nat) :
    Test (one e) c K ↔ e.eval c K < e.eval (c+1) 0 := by
  constructor
  · rintro ⟨i,_,lt⟩
    exact lt
  · intro h
    exact ⟨0, fun j hj => False.elim (by omega), h⟩

theorem both_needed :
    (Test (one mixed) 0 (bound (one mixed)) ∧ ¬ Test (one mixed) 1 (bound (one mixed))) ∧
    (¬ Test (one plateau) 0 (bound (one plateau)) ∧ Test (one plateau) 1 (bound (one plateau))) := by
  simp only [one_test]
  decide

/-- No finite set of payload increments fixed independently of the grammar suffices.
The same counterexample passes all smaller increments at all counters and payloads. -/
theorem unbounded_test_size (B : Nat) :
    ∃ e : MeasureExpr,
      (∀ c p L : Nat, L ≤ B → e.eval c (p+L) < e.eval (c+1) p) ∧ ¬ OrientsDupStep e.eval := by
  refine ⟨.add (.smul (B+1) .counter) .payload, ?_, ?_⟩
  · intro c p L le
    simp only [MeasureExpr.eval, Nat.mul_succ]
    omega
  · intro h
    have bad := h 0 0 (B+1) (Nat.succ_pos _)
    simp [MeasureExpr.eval] at bad

open ObservationBoundary.Methods.OrientationClosure.SchemaCore
open ObservationBoundary.Methods.OrientationClosure.AttainedPairs

def Beats (M : VecMeasure (d+1)) {ν : Type} (b s n : FreeTerm ν) : Prop :=
  let lhs := FreeTerm.recur b s (.succ n)
  let rhs := FreeTerm.wrap s (.recur b s n)
  VecLexLt (M.eval (counterObservation rhs) (payloadObservation rhs))
    (M.eval (counterObservation lhs) (payloadObservation lhs))

def Probe (M : VecMeasure (d+1)) (ν : Type) (c : Nat) : Prop :=
  Beats M (.zero : FreeTerm ν) (closedEmbed (payloadTerm (bound M - 1)))
    (closedEmbed (counterTerm c))

theorem probe_iff (M : VecMeasure (d+1)) (ν : Type) (c : Nat) :
    Probe M ν c ↔ Test M c (bound M) := by
  have hs := bound_pos M
  simp only [Probe, Beats, Test, counterObservation, payloadObservation, succPrefix,
    succPrefix_closedEmbed, succPrefix_counterTerm, payloadObservation_closedEmbed,
    payloadObservation_payloadTerm, Nat.add_zero, Nat.sub_add_cancel hs]

theorem concrete_iff (M : VecMeasure (d+1)) (ν : Type) :
    (∀ b s n : FreeTerm ν, Beats M b s n) ↔ Probe M ν 0 ∧ Probe M ν 1 := by
  constructor
  · intro h
    exact ⟨h _ _ _, h _ _ _⟩
  · rw [probe_iff, probe_iff, ← two_tests]
    intro h b s n
    obtain ⟨he,hp⟩ := successor_profile b s n
    simp only [Beats, he, hp]
    exact h _ _ _ (Nat.succ_pos _)

theorem executable_iff (M : VecMeasure (d+1)) (ν : Type) :
    accepts M = true ↔ ∀ b s n : FreeTerm ν, Beats M b s n := by
  rw [accepts_iff, two_tests, concrete_iff, probe_iff, probe_iff]

theorem rejection (M : VecMeasure (d+1)) (ν : Type) (h : accepts M = false) :
    ¬ Probe M ν 0 ∨ ¬ Probe M ν 1 := by
  by_contra! bad
  have yes := (executable_iff M ν).mpr ((concrete_iff _ _).mpr bad)
  rw [h] at yes
  contradiction

open ObservationBoundary.Methods.OrientationClosure.ExposedCounter
open ObservationBoundary.Methods.OrientationClosure.LinearCallComparison

def sumAtZero (M : VecMeasure (d+1)) (c : Nat) : Nat :=
  ∑ i : Fin (d+1), (M i).eval c 0

theorem sum_strict (M : VecMeasure (d+1)) (yes : accepts M = true) :
    StrictMono (sumAtZero M) := by
  apply strictMono_nat_of_lt_succ
  intro c
  obtain ⟨i,_,lt⟩ := (accepts_iff M).mp yes c 0 1 le_rfl
  unfold sumAtZero
  apply Finset.sum_lt_sum
  · intro j _
    exact eval_counterMonotone (M j) 0 c
  · exact ⟨i, Finset.mem_univ i, (eval_payloadMonotone (M i) c 0 (0+1) (by decide)).trans_lt lt⟩

theorem sum_compatible {ν : Type} (M : VecMeasure (d+1)) (yes : accepts M = true)
    {r : FreeTerm ν → Nat} (hr : Admissible r) :
    Admissible (fun t => sumAtZero M (r t)) :=
  ⟨fun _ _ step => (sum_strict M yes).monotone (hr.1 step),
    fun t => sum_strict M yes (hr.2 t)⟩

theorem sum_minimum {ν : Type} (M : VecMeasure (d+1)) (yes : accepts M = true)
    {r : FreeTerm ν → Nat} (hr : Admissible r) (t : FreeTerm ν) :
    exposed t ≤ sumAtZero M (r t) :=
  (least_counter ν).2 (sum_compatible M yes hr) t

theorem termination_from_vector {ν : Type} (M : VecMeasure (d+1)) (yes : accepts M = true)
    {r : FreeTerm ν → Nat} (hr : Admissible r) :
    WellFounded (fun u t : FreeTerm ν => ContextStep t u) :=
  termination_of_marked_rank (fun t => sumAtZero M (r t))
    (fun h => (sum_compatible M yes hr).1 h) (sum_compatible M yes hr).2

end ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests

#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.freezeZero
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.freeze_eval
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.blind_of_small
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.zero_of_small
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.lex_of_prefix
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.prefix_at
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.bound
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.bound_pos
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.below
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.Test
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.at_zero
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.later_strict
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.at_positive
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.two_tests
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.instDecidableTest
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.accepts
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.accepts_iff
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.plateau
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.mixed
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.exampleVector
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.active_secondary
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.one
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.one_test
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.both_needed
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.unbounded_test_size
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.Beats
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.Probe
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.probe_iff
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.concrete_iff
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.executable_iff
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.rejection
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.sumAtZero
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.sum_strict
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.sum_compatible
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.sum_minimum
#print axioms ObservationBoundary.Methods.OrientationClosure.LexicographicTwoTests.termination_from_vector
