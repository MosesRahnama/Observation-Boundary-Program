import ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual

set_option autoImplicit false

/-!
# Calls on fixed inputs and calls on a prescribed channel

A six-entry partial table has the two rows of three required values.
The information order is flat on each entry. The fixed-point argument
applies to terms with no ternary call inside another. A separate
construction covers a head channel with an arbitrary argument.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation
open ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual
open ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue (V neg bit bit_refines)

abbrev Six := Bool → V → V
def ordered (p q : Six) := ∀ i x, p i x ≠ none → p i x = q i x

def lookup (p : Six) (x y z : V) : V :=
  if x = y ∧ y = z then p false x
  else if x = neg z ∧ y = some true then p true z else none

def algebra (p : Six) : SymbolInterp Nat V where
  op
    | 0,[] => some false
    | 1,[] => some true
    | 2,[x] => neg x
    | 3,[x,y,z] => lookup p x y z
    | _,_ => none

def value (p : Six) (x : V) (a : T) := (algebra p).eval (fun _ => x) a

theorem diagonal (p : Six) (x : V) : lookup p x x x = p false x := by simp [lookup]

theorem gamma (p : Six) (x : V) : lookup p (neg x) (some true) x = p true x := by
  have ne : ¬ (neg x = some true ∧ some true = x) := by
    rintro ⟨e,rfl⟩;cases e
  simp [lookup,ne]

theorem certified {p : Six} {a b : T} (hv : Legal (rules a b))
    (l : ∀ x, value p x a = p false x) (r : ∀ x, value p x b = p true x) :
    UNconv (rules a b) ∧ UNred (rules a b) := by
  apply by_model (I := algebra p) (ρ := fun _ => none) _ hv
  refine ⟨?_,?_⟩
  · intro w hw ρ
    simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · change lookup p (ρ 0) (ρ 0) (ρ 0) = (algebra p).eval ρ a
      rw [evaluate_unary _ ρ (unary hv).1,diagonal]
      exact (l _).symm
    · change lookup p (neg (ρ 0)) (some true) (ρ 0) = (algebra p).eval ρ b
      rw [evaluate_unary _ ρ (unary hv).2,gamma]
      exact (r _).symm
  · exact (by decide : neg (some false) ≠ neg (neg (some false)))

inductive Single : T → Prop where
  | plain {t} : ¬ Uses t → Single t
  | next {t} : Single t → Single (S t)
  | call {x y z} : ¬ Uses x → ¬ Uses y → ¬ Uses z → Single (F x y z)

theorem constant_inputs (p q : Six) {a : T} (na : ¬ Uses a) (x : V) :
    value p x a = value q x a :=
  independent _ _ (by
    intro f ne xs
    simp only [algebra]
    split <;> first | rfl | contradiction) na _

theorem monotone_lookup {p q : Six} (h : ordered p q) (x y z : V)
    (ok : lookup p x y z ≠ none) : lookup p x y z = lookup q x y z := by
  unfold lookup at *
  split
  · rename_i e; rw [if_pos e] at ok; exact h _ _ ok
  · rename_i e; rw [if_neg e] at ok
    split
    · rename_i g; rw [if_pos g] at ok; exact h _ _ ok
    · rfl

theorem monotone_value {p q : Six} (h : ordered p q) {a : T} (ha : Single a)
    (x : V) (k : value p x a ≠ none) : value p x a = value q x a := by
  induction ha with
  | plain e => exact constant_inputs _ _ e _
  | @next a _ ih =>
    change neg (value p x a) ≠ none at k
    apply congrArg neg
    exact ih (by intro e;rw [e] at k;exact k rfl)
  | @call a b c ha hb hc =>
    change lookup p (value p x a) (value p x b) (value p x c) =
      lookup q (value q x a) (value q x b) (value q x c)
    rw [← constant_inputs p q ha,← constant_inputs p q hb,← constant_inputs p q hc]
    exact monotone_lookup h _ _ _ k

def measure (p : Six) : Nat :=
  bit (p false none) + bit (p false (some false)) + bit (p false (some true)) +
  bit (p true none) + bit (p true (some false)) + bit (p true (some true))

theorem upper (p : Six) : measure p ≤ 6 := by
  have b (x : V) : bit x ≤ 1 := by unfold bit;split <;> omega
  have := b (p false none)
  have := b (p false (some false))
  have := b (p false (some true))
  have := b (p true none)
  have := b (p true (some false))
  have := b (p true (some true))
  unfold measure
  omega

theorem strict_progress {p q : Six} (h : ordered p q) :
    p = q ∨ measure p < measure q := by
  have n0 := bit_refines (h false none)
  have a0 := bit_refines (h false (some false))
  have b0 := bit_refines (h false (some true))
  have n1 := bit_refines (h true none)
  have a1 := bit_refines (h true (some false))
  have b1 := bit_refines (h true (some true))
  by_cases e : measure p < measure q
  · exact .inr e
  left
  unfold measure at e
  funext i x
  rcases i with _|_ <;> rcases x with _|(_|_)
  · exact n0.2 (by omega)
  · exact a0.2 (by omega)
  · exact b0.2 (by omega)
  · exact n1.2 (by omega)
  · exact a1.2 (by omega)
  · exact b1.2 (by omega)

def update (a b : T) (p : Six) : Six :=
  fun i x => value p x (if i then b else a)

def run (a b : T) : Nat → Six
  | 0 => fun _ _ => none
  | n+1 => update a b (run a b n)

theorem single_step {a b : T} (ha : Single a) (hb : Single b) (n : Nat) :
    ordered (run a b n) (run a b (n+1)) := by
  induction n with
  | zero => intro i j e;exact (e rfl).elim
  | succ n ih =>
    intro i x e
    exact monotone_value ih (a := if i then b else a) (by split <;> assumption) x e

theorem fixed {a b : T} (ha : Single a) (hb : Single b) :
    run a b 6 = run a b 7 := by
  have le : ∀ n, run a b n ≠ run a b (n+1) → n < measure (run a b (n+1)) := by
    intro n
    induction n with
    | zero => intro d;exact Nat.lt_of_le_of_lt (Nat.zero_le _) ((strict_progress (single_step ha hb 0)).resolve_left d)
    | succ n ih =>
      intro d
      have e := ih (fun p => d (congrArg (update a b) p))
      exact Nat.lt_of_le_of_lt e ((strict_progress (single_step ha hb (n+1))).resolve_left d)
  by_contra bad
  exact Nat.not_lt_of_ge (upper _) (le 6 bad)

theorem solve_single {a b : T} (hv : Legal (rules a b)) (ha : Single a) (hb : Single b) :
    UNconv (rules a b) ∧ UNred (rules a b) := by
  have e := fixed ha hb
  exact certified (p := run a b 6) hv (fun x => (congrFun (congrFun e false) x).symm)
    (fun x => (congrFun (congrFun e true) x).symm)

def Hard (t : T) : Prop :=
  ∃ u v w, t = S (F u v w) ∧ (Uses u ∨ Uses v ∨ Uses w) ∧
    ¬ (u = v ∧ v = w) ∧ ¬ (u = S w ∧ v = S Z)

def rows (l r : V) : Six := fun i _ => if i then r else l

theorem at_delta (l r : V) (t : T) (x : V) :
    value (rows l r) x (S (F t t t)) = neg l := by
  change neg (lookup (rows l r) (value (rows l r) x t) (value (rows l r) x t) (value (rows l r) x t)) = _
  rw [diagonal]
  rfl

theorem at_gamma (l r : V) (t : T) (x : V) :
    value (rows l r) x (S (F (S t) (S Z) t)) = neg r := by
  change neg (lookup (rows l r) (neg (value (rows l r) x t)) (some true) (value (rows l r) x t)) = _
  rw [gamma]
  rfl

theorem delta_left (t : T) (hv : Legal (rules (S (F t t t)) Z)) :
    UNconv (rules (S (F t t t)) Z) :=
  (certified (p := rows none (some false)) hv (at_delta _ _ t) (fun _ => rfl)).1

theorem gamma_left (t : T) (hv : Legal (rules (S (F (S t) (S Z) t)) Z)) :
    UNconv (rules (S (F (S t) (S Z) t)) Z) :=
  (certified (p := rows (some true) (some false)) hv (at_gamma _ _ t) (fun _ => rfl)).1

theorem delta_right (t : T) (hv : Legal (rules Z (S (F t t t)))) :
    UNconv (rules Z (S (F t t t))) :=
  (certified (p := rows (some false) (some true)) hv (fun _ => rfl) (at_delta _ _ t)).1

theorem gamma_right (t : T) (hv : Legal (rules Z (S (F (S t) (S Z) t)))) :
    UNconv (rules Z (S (F (S t) (S Z) t))) :=
  (certified (p := rows (some false) none) hv (fun _ => rfl) (at_gamma _ _ t)).1

theorem plain_zero : Single Z := by
  apply Single.plain
  rintro ⟨xs,h⟩
  change Subterm _ (.app 0 []) at h
  cases h with | arg m _ => simp at m

theorem extract {t : T} (o : Outer t) (ns : ¬ Single t)
    (nd : ∀ q, t ≠ S (F q q q)) (ng : ∀ q, t ≠ S (F (S q) (S Z) q)) : Hard t := by
  obtain ⟨u,v,w,rfl⟩ := o
  refine ⟨u,v,w,rfl,?_,?_,?_⟩
  · by_contra! h
    exact ns (.next (.call h.1 h.2.1 h.2.2))
  · rintro ⟨rfl,rfl⟩
    exact nd _ rfl
  · rintro ⟨rfl,rfl⟩
    exact ng _ rfl

theorem narrow {a b : T} (hv : Legal (rules a b)) (ga : Grammar a) (gb : Grammar b)
    (bad : ¬ UNconv (rules a b)) :
    (a = Z ∧ Hard b) ∨ (b = Z ∧ Hard a) := by
  rcases residual hv ga gb bad with ⟨rfl,h⟩|⟨rfl,h⟩
  · refine .inl ⟨rfl,extract h (fun s => bad (solve_single hv plain_zero s).1) ?_ ?_⟩
    · rintro t rfl;exact bad (delta_right t hv)
    · rintro t rfl;exact bad (gamma_right t hv)
  · refine .inr ⟨rfl,extract h (fun s => bad (solve_single hv s plain_zero).1) ?_ ?_⟩
    · rintro t rfl;exact bad (delta_left t hv)
    · rintro t rfl;exact bad (gamma_left t hv)

end ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation

#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.Six
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.ordered
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.lookup
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.algebra
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.value
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.diagonal
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.gamma
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.certified
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.Single
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.constant_inputs
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.monotone_lookup
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.monotone_value
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.measure
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.upper
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.strict_progress
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.update
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.run
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.single_step
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.fixed
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.solve_single
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.Hard
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.rows
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.at_delta
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.at_gamma
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.delta_left
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.gamma_left
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.delta_right
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.gamma_right
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.plain_zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.extract
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.narrow
