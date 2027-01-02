import ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
import ObservationBoundary.Meta.UniqueNormalization.FiniteDownClosure
import ObservationBoundary.Meta.UniqueNormalization.FiniteRationalUnification

set_option autoImplicit false

/-!
# A total checker for one proposed counterexample to Problem 79

The checker reads a finite list of rules and the terms visited after
the starting constant. Matching is simultaneous on both sides of a rule.
The source size bounds the depth of a single step, never the path length.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction

abbrev T := Term Nat Nat
abbrev Rules := TRS Nat Nat
variable {R : Rules} {x y : T}

def one (p : T → T → Bool) : List T → List T → Bool
  | a :: xs,b :: ys => (p a b && decide (xs = ys)) || (decide (a = b) && one p xs ys)
  | _,_ => false

theorem one_sound {p : T → T → Bool} (sound : ∀ a b, p a b = true → Step R a b)
    (f : Nat) (xs ys : List T) (h : one p xs ys = true) :
    ∀ pre, Step R (.app f (pre ++ xs)) (.app f (pre ++ ys)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [one] at h
  | cons a xs ih =>
    cases ys with
    | nil => simp [one] at h
    | cons b ys =>
      simp only [one,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
      intro pre
      rcases h with ⟨pab,rfl⟩|⟨rfl,t⟩
      · exact .arg f pre _ (sound _ _ pab)
      · simpa using ih _ t (pre ++ [a])

theorem one_at {p : T → T → Bool} (pre post : List T) (h : p x y = true) :
    one p (pre ++ x :: post) (pre ++ y :: post) = true := by
  induction pre with
  | nil => simp [one,h]
  | cons a as ih => simp [one,ih]

def children (p : T → T → Bool) (x y : T) : Bool :=
  match x,y with
  | .app f xs,.app g ys => decide (f = g) && one p xs ys
  | _,_ => false

def stepFuel (R : Rules) : Nat → T → T → Bool
  | 0,x,y => FiniteMatching.rootMatches R x y
  | n+1,x,y => FiniteMatching.rootMatches R x y || children (stepFuel R n) x y

theorem sound (R : Rules) (n : Nat) (x y : T) (h : stepFuel R n x y = true) :
    Step R x y := by
  induction n generalizing x y with
  | zero => exact .root ((FiniteMatching.rootMatches_iff ..).mp h)
  | succ n ih =>
    rw [stepFuel,Bool.or_eq_true] at h
    rcases h with r|u
    · exact .root ((FiniteMatching.rootMatches_iff ..).mp r)
    cases x with
    | var => cases u
    | app f xs =>
      cases y with
      | var => cases u
      | app g ys =>
        change (decide (f = g) && one (stepFuel R n) xs ys) = true at u
        obtain ⟨eq,inside⟩ := Bool.and_eq_true _ _ |>.mp u
        obtain rfl := of_decide_eq_true eq
        exact one_sound ih f xs ys inside []

theorem complete (h : Step R x y) (n : Nat) (le : x.size ≤ n) :
    stepFuel R n x y = true := by
  induction h generalizing n with
  | root r =>
    have a := (FiniteMatching.rootMatches_iff ..).mpr r
    cases n <;> simp [stepFuel,a]
  | @arg f pre post a b _ ih =>
    have lt : a.size < (Term.app f (pre ++ a :: post)).size :=
      Term.size_lt_of_mem (by simp)
    cases n with
    | zero => omega
    | succ n =>
      have m := one_at pre post (ih n (by omega))
      simp [stepFuel,children,m]

def step (R : Rules) (x y : T) : Bool := stepFuel R x.size x y
theorem step_iff : step R x y = true ↔ Step R x y :=
  ⟨sound R _ _ _,fun h => complete h _ (le_refl _)⟩

def adjacent (R : Rules) (x y : T) := step R x y || step R y x
theorem adjacent_iff : adjacent R x y = true ↔ convStep R x y := by
  simp only [adjacent,Bool.or_eq_true,step_iff,convStep]

def follow (R : Rules) (x : T) : List T → T → Bool
  | [],y => decide (x = y)
  | z :: ts,y => adjacent R x z && follow R z ts y

theorem follow_snoc (R : Rules) (x : T) (ts : List T) (z y : T) :
    follow R x (ts ++ [z]) y = true ↔
      z = y ∧ ∃ a, follow R x ts a = true ∧ convStep R a z := by
  induction ts generalizing x with
  | nil => simp [follow,adjacent_iff,and_comm]
  | cons a ts ih =>
    simp only [List.cons_append,follow,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,eq,b,p,q⟩
      exact ⟨eq,b,⟨h,p⟩,q⟩
    · rintro ⟨eq,b,⟨h,p⟩,q⟩
      exact ⟨h,eq,b,p,q⟩

theorem follow_iff {ts : List T} : follow R x ts y = true ↔ Path R x ts y := by
  constructor
  · induction ts using List.reverseRecOn generalizing y with
    | nil =>
      intro h
      obtain rfl := of_decide_eq_true (show decide (x = y) = true from h)
      exact .nil
    | append_singleton ts z ih =>
      intro h
      obtain ⟨rfl,a,p,q⟩ := (follow_snoc ..).mp h
      exact .snoc (ih p) q
  · intro p
    induction p with
    | nil => simp [follow]
    | snoc _ h ih => exact (follow_snoc ..).mpr ⟨rfl,_,ih,h⟩

def legalB (R : Rules) : Bool :=
  R.all (fun r => (Term.varOccurrences r.rhs).all (fun v => decide (v ∈ Term.varOccurrences r.lhs)))

theorem legal_iff : legalB R = true ↔ Legal R := by
  simp only [legalB,List.all_eq_true,decide_eq_true_eq,Legal,varOccurs_iff_mem_varOccurrences]

def inert (R : Rules) (k : Nat) : Bool := R.all (fun r => decide (r.lhs ≠ atom k))

theorem inert_iff (k : Nat) : inert R k = true ↔ NormalForm R (atom k) := by
  simp only [inert,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h y st
    rcases Step.app_inv st with ⟨r,hr,s,eq,_⟩|⟨pre,post,a,b,eq,_⟩
    · obtain ⟨g,xs,l⟩ := Rule.lhs_app r
      apply h r hr
      rw [l] at eq ⊢
      cases xs <;> simp [atom] at eq ⊢
      exact eq.symm
    · simp at eq
  · intro n r hr eq
    exact n _ (.root ⟨r,hr,Term.var,by rw [eq]; rfl,rfl⟩)

def allGround (ts : List T) : Bool :=
  ts.all (fun t => (Term.varOccurrences t).isEmpty)

theorem ground_iff (ts : List T) : allGround ts = true ↔ ∀ t ∈ ts, Ground t := by
  simp only [allGround,List.all_eq_true,List.isEmpty_iff,Ground,varOccurs_iff_mem_varOccurrences]
  constructor
  · intro h t ht a
    rw [h _ ht]
    simp
  · intro h t ht
    cases e : Term.varOccurrences t with
    | nil => rfl
    | cons a as => exact (h t ht a (by rw [e]; simp)).elim

def accepts (R : Rules) (ts : List T) : Bool :=
  FiniteRationalUnification.nonOmegaDecision R && (legalB R &&
    (inert R 0 && (inert R 1 && (follow R (atom 0) ts (atom 1) && allGround ts))))

theorem accepts_iff (R : Rules) (ts : List T) : accepts R ts = true ↔ Witness R ts := by
  simp only [accepts,Bool.and_eq_true,FiniteRationalUnification.nonOmegaDecision_true_iff,
    legal_iff,inert_iff,follow_iff,ground_iff,Witness]

theorem all_reject_iff :
    (∀ R ts, accepts R ts = false) ↔ AllUnique Nat Nat := by
  rw [← fixed_iff]
  simp only [Exclusion,← accepts_iff,Bool.not_eq_true]

theorem family_failure {σ : Type*} {ν : Type*} {P : RuleFamily σ ν}
    (hn : RuleFamily.NonOmegaOverlapping P) (hv : VariableReduction.LegalFamily P)
    (bad : ¬ RuleFamily.UNconv P) : ∃ R ts, accepts R ts = true := by
  obtain ⟨R,ts,h⟩ := GroundConstantReduction.reduce hn hv bad
  exact ⟨R,ts,(accepts_iff ..).mpr h⟩

theorem accepted_failure {R : Rules} {ts : List T} (h : accepts R ts = true) :
    NonOmegaOverlapping R ∧ Legal R ∧ ¬ UNconv R := by
  have w := (accepts_iff ..).mp h
  exact ⟨w.1,w.2.1,refutes w⟩

end ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck

#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.T
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.Rules
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.one
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.one_sound
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.one_at
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.children
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.stepFuel
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.sound
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.complete
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.step
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.step_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.adjacent
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.adjacent_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.follow
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.follow_snoc
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.follow_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.legalB
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.legal_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.inert
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.inert_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.allGround
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.ground_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.accepts
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.accepts_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.all_reject_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.family_failure
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.accepted_failure
