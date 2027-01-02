import ObservationBoundary.Meta.Methods.OrientationClosure.StoppingStepBoundary

set_option autoImplicit false

/-!
# Natural ranks on the three readings

The first part has no grammar restriction. Every positive depth admits
every counter and payload. Depth zero admits only counter zero.
The second part classifies expressions built from the three variables,
constants, addition, multiplication, maximum and natural scaling.
-/
namespace ObservationBoundary.Methods.OrientationClosure.TripleOrientation

open ObservationBoundary.Methods.OrientationClosure.SchemaCore
open ObservationBoundary.Methods.OrientationClosure.AttainedPairs
open ObservationBoundary.Methods.OrientationClosure.StoppingStepBoundary
open ObservationBoundary.Meta.BoundaryGeneral.DirectMeasureGrammarClosure

variable {ν : Type}

abbrev Score := Nat → Nat → Nat → Nat

def value (m : Score) (t : FreeTerm ν) : Nat :=
  m (counterObservation t) (stopCount t) (payloadObservation t)

def Ranks (R : FreeTerm ν → FreeTerm ν → Prop) (m : Score) : Prop :=
  ∀ ⦃t u⦄, R t u → value m u < value m t

def Reach (c d : Nat) : Prop := d = 0 → c = 0

theorem observed (t : FreeTerm ν) : Reach (counterObservation t) (stopCount t) := by
  induction t with
  | wrap _ _ _ ih => exact ih
  | recur _ _ _ _ _ _ => intro h; simp [stopCount] at h
  | _ => intro _; rfl

def base (ν : Type) (p : Nat) : Nat → FreeTerm ν
  | 0 => closedEmbed (payloadTerm p)
  | d + 1 => .recur (base ν p d) .zero .zero

theorem base_record (ν : Type) (p d : Nat) :
    counterObservation (base ν p d) = 0 ∧ stopCount (base ν p d) = d ∧
    payloadObservation (base ν p d) = p := by
  induction d with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · rw [base, counterObservation_closedEmbed, counterObservation_payloadTerm]
    · simp only [base]
      induction p with
      | zero => rfl
      | succ _ ih => exact ih
    · rw [base, payloadObservation_closedEmbed, payloadObservation_payloadTerm]
  | succ d ih =>
    simp only [base, counterObservation, stopCount, payloadObservation, succPrefix,
      ih.1, ih.2.1, ih.2.2, and_self]

theorem attained (ν : Type) (c d p : Nat) (h : Reach c d) :
    ∃ t : FreeTerm ν, counterObservation t = c ∧ stopCount t = d ∧ payloadObservation t = p := by
  cases d with
  | zero =>
    rw [h rfl]
    exact ⟨base ν p 0, base_record ν p 0⟩
  | succ d =>
    obtain ⟨hc, hd, hp⟩ := base_record ν p d
    refine ⟨.recur (base ν p d) .zero (closedEmbed (counterTerm c)), ?_, ?_, ?_⟩
    · rw [counterObservation, succPrefix_closedEmbed, succPrefix_counterTerm, hc, Nat.add_zero]
    · rw [stopCount, hd]
    · exact hp

def Sip (m : Score) : Prop :=
  ∀ c d p L, 1 ≤ L → m c (d+1) (p+L) < m (c+1) (d+1) p

def Stop (m : Score) : Prop :=
  ∀ c d p, Reach c d → m c d p < m c (d+1) p

theorem necessary {m : Score} (h : Ranks (RootStep (ν := ν)) m) : Sip m ∧ Stop m := by
  constructor
  · intro c d p L hL
    obtain ⟨hc, hd, hp⟩ := base_record ν p d
    have hs := h (RootStep.recurSucc (base ν p d)
      (closedEmbed (payloadTerm (L-1))) (closedEmbed (counterTerm c)))
    simp only [value, counterObservation, payloadObservation, stopCount, succPrefix, hc, hd, hp,
      succPrefix_closedEmbed, succPrefix_counterTerm, payloadObservation_closedEmbed,
      payloadObservation_payloadTerm, Nat.add_zero] at hs
    rwa [show L - 1 + p + 1 = p + L by omega] at hs
  · intro c d p ok
    obtain ⟨b, hc, hd, hp⟩ := attained ν c d p ok
    have hs := h (RootStep.recurZero b .zero)
    simpa only [value, counterObservation, payloadObservation, stopCount, succPrefix, hc, hd, hp,
      Nat.zero_add] using hs

theorem spine_shape {t u : FreeTerm ν} (h : SpineStep t u) :
    (counterObservation t = counterObservation u + 1 ∧ stopCount t = stopCount u ∧
      0 < stopCount u ∧ payloadObservation t < payloadObservation u) ∨
    (counterObservation t = counterObservation u ∧ stopCount t = stopCount u + 1 ∧
      payloadObservation t = payloadObservation u) := by
  induction h with
  | root hr =>
    cases hr with
    | recurZero b s => right; simp [counterObservation, stopCount, payloadObservation, succPrefix]
    | recurSucc b s n =>
      left
      refine ⟨(successor_profile b s n).1, rfl, Nat.succ_pos _, ?_⟩
      rw [(successor_profile b s n).2]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  | wrapRight s _ ih =>
    simp only [counterObservation, stopCount, payloadObservation]
    omega
  | recurBase s n _ ih =>
    simp only [counterObservation, stopCount, payloadObservation]
    omega

theorem sufficient (ν : Type) {m : Score} (hs : Sip m) (hz : Stop m) :
    Ranks (SpineStep (ν := ν)) m := by
  intro t u hu
  unfold value
  rcases spine_shape hu with ⟨hc, hd, hd0, hp⟩ | ⟨hc, hd, hp⟩
  · rw [hc, hd]
    have r := hs (counterObservation u) (stopCount u - 1) (payloadObservation t)
      (payloadObservation u - payloadObservation t) (by omega)
    rwa [show stopCount u - 1 + 1 = stopCount u by omega,
      show payloadObservation t + (payloadObservation u - payloadObservation t) =
        payloadObservation u by omega] at r
  · rw [hc, hd, hp]
    exact hz _ _ _ (observed u)

theorem root_iff_spine (ν : Type) (m : Score) :
    Ranks (RootStep (ν := ν)) m ↔ Ranks (SpineStep (ν := ν)) m :=
  ⟨fun h => sufficient ν (necessary h).1 (necessary h).2, fun h _ _ s => h (.root s)⟩

theorem root_iff_tests (ν : Type) (m : Score) :
    Ranks (RootStep (ν := ν)) m ↔ Sip m ∧ Stop m :=
  ⟨necessary, fun h => (root_iff_spine ν m).mpr (sufficient ν h.1 h.2)⟩

theorem least {m : Score} (h : Ranks (RootStep (ν := ν)) m) (c d p : Nat)
    (ok : Reach c d) : c + d ≤ m c d p := by
  obtain ⟨hs, hz⟩ := necessary h
  induction c generalizing d p with
  | zero =>
    induction d with
    | zero => exact Nat.zero_le _
    | succ d ih =>
      have a := ih (fun _ => rfl)
      have b := hz 0 d p (fun _ => rfl)
      omega
  | succ c ih =>
    cases d with
    | zero => exact False.elim (Nat.succ_ne_zero c (ok rfl))
    | succ d =>
      have a := ih (d+1) (p+1) (by intro he; omega)
      have b := hs c d p 1 le_rfl
      omega

theorem least_spine (ν : Type) :
    Ranks (SpineStep (ν := ν)) (fun c d _ => c + d) ∧
    ∀ m, Ranks (RootStep (ν := ν)) m → ∀ t : FreeTerm ν,
      counterObservation t + stopCount t ≤ value m t :=
  ⟨fun _ _ h => Nat.lt_of_succ_le (counter_add_stopCount_spine h).le,
    fun _ h t => least h _ _ _ (observed t)⟩

inductive Expr where
  | counter
  | pending
  | payload
  | const (k : Nat)
  | add (a b : Expr)
  | mul (a b : Expr)
  | max (a b : Expr)
  | smul (k : Nat) (a : Expr)

def slice (d : Nat) : Expr → MeasureExpr
  | .counter => .counter
  | .pending => .const d
  | .payload => .payload
  | .const k => .const k
  | .add a b => .add (slice d a) (slice d b)
  | .mul a b => .mul (slice d a) (slice d b)
  | .max a b => .max (slice d a) (slice d b)
  | .smul k a => .smul k (slice d a)

def score (e : Expr) : Score := fun c d p => (slice d e).eval c p

theorem depth_mono (e : Expr) (c p d d' : Nat) (h : d ≤ d') :
    score e c d p ≤ score e c d' p := by
  unfold score
  induction e with
  | counter | payload | const _ => exact le_rfl
  | pending => exact h
  | add _ _ ha hb => exact Nat.add_le_add ha hb
  | mul _ _ ha hb => exact Nat.mul_le_mul ha hb
  | max _ _ ha hb => exact max_le_max ha hb
  | smul k _ ha => exact Nat.mul_le_mul_left k ha

/-- Even the zero slice is blind, including the unattained positive counters there. -/
theorem all_blind (e : Expr) (hs : Sip (score e)) (d : Nat) :
    PayloadBlind (slice d e).eval := by
  have pos (j : Nat) : PayloadBlind (slice (j+1) e).eval :=
    orients_implies_payload_blind _ (fun c p L hL => hs c j p L hL)
  cases d with
  | succ j => exact pos j
  | zero =>
    intro c p q
    rcases eval_section_const_or_unbounded (slice 0 e) c with fixed | unbounded
    · exact fixed p q
    obtain ⟨x, hx⟩ := unbounded ((slice 1 e).eval c 0 + 1)
    have hm : (slice 0 e).eval c x ≤ (slice 1 e).eval c x := depth_mono e c x 0 1 (by decide)
    rw [pos 0 c x 0] at hm
    exact False.elim (Nat.not_succ_le_self _ (hx.trans hm))

/-- The two strict tests inspect payload zero after independence is proved. -/
def Boundary (e : Expr) : Prop :=
  (∀ d, PayloadBlind (slice d e).eval) ∧
  (∀ c d, score e c (d+1) 0 < score e (c+1) (d+1) 0) ∧
  (∀ c d, Reach c d → score e c d 0 < score e c (d+1) 0)

theorem root_iff_boundary (ν : Type) (e : Expr) :
    Ranks (RootStep (ν := ν)) (score e) ↔ Boundary e := by
  rw [root_iff_tests]
  constructor
  · rintro ⟨hs, hz⟩
    refine ⟨all_blind e hs, ?_, fun c d ok => hz c d 0 ok⟩
    intro c d
    have h := hs c d 0 1 le_rfl
    unfold score at h
    rw [all_blind e hs (d+1) c (0+1) 0] at h
    exact h
  · rintro ⟨hb, hc, hd⟩
    constructor
    · intro c d p L _
      unfold score
      rw [hb (d+1) c (p+L) 0, hb (d+1) (c+1) p 0]
      exact hc c d
    · intro c d p ok
      unfold score
      rw [hb d c p 0, hb (d+1) c p 0]
      exact hd c d ok

theorem spine_iff_boundary (ν : Type) (e : Expr) :
    Ranks (SpineStep (ν := ν)) (score e) ↔ Boundary e :=
  (root_iff_spine ν _).symm.trans (root_iff_boundary ν e)

/-- Counter times depth plus depth orients, despite the constant zero slice. -/
def depthProduct : Expr := .add (.mul .counter .pending) .pending

theorem strict_at_zero_unnecessary (ν : Type) :
    Ranks (SpineStep (ν := ν)) (score depthProduct) ∧
    ¬ CounterStrict (slice 0 depthProduct).eval := by
  constructor
  · apply (spine_iff_boundary ν _).mpr
    refine ⟨fun _ _ _ _ => rfl, ?_, ?_⟩
    · intro c d
      simp only [depthProduct, score, slice, MeasureExpr.eval, Nat.succ_mul]
      omega
    · intro c d _
      simp only [depthProduct, score, slice, MeasureExpr.eval, Nat.mul_succ]
      omega
  · intro h
    exact Nat.lt_irrefl 0 (h 0 0)

#print axioms Score
#print axioms value
#print axioms Ranks
#print axioms Reach
#print axioms observed
#print axioms base
#print axioms base_record
#print axioms attained
#print axioms Sip
#print axioms Stop
#print axioms necessary
#print axioms spine_shape
#print axioms sufficient
#print axioms root_iff_spine
#print axioms root_iff_tests
#print axioms least
#print axioms least_spine
#print axioms Expr
#print axioms slice
#print axioms score
#print axioms depth_mono
#print axioms all_blind
#print axioms Boundary
#print axioms root_iff_boundary
#print axioms spine_iff_boundary
#print axioms depthProduct
#print axioms strict_at_zero_unnecessary

end ObservationBoundary.Methods.OrientationClosure.TripleOrientation
