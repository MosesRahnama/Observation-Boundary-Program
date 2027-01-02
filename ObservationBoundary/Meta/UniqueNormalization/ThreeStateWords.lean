import ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation

set_option autoImplicit false

/-!
# A three-state argument for unary words of every length

A word may start at the variable or at either constant. The successor
and the chosen use of the ternary operation may alternate without a bound.
The proof uses a preserved relation on three evaluations. No enumeration
of words or finite upper bound on their depth is required.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual (O)
open ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation (flip3)

abbrev V := Fin 3

def channel (i z : V) : V :=
  if z = 2 then 0 else if z = 1 then i else flip3 i

def holds (a b c : V) : Bool :=
  decide ((a = 2 ∧ b = 2 ∧ c = 2) ∨
    (a ≠ 2 ∧ b ≠ 2 ∧ (a = b ↔ c ≠ 2)))

theorem starts : ∀ z, holds z z z = true := by decide
theorem swap_preserves :
    ∀ a b c, holds a b c = true → holds (flip3 a) (flip3 b) (flip3 c) = true := by decide
theorem channel_preserves :
    ∀ a b c, holds a b c = true →
      holds (channel 0 a) (channel 1 b) (channel 2 c) = true := by decide
theorem covered : ∀ a b c, holds a b c = true → a = 0 ∨ b = 1 ∨ c = 2 := by decide

inductive Word where
  | var
  | zero
  | one
  | succ (t : Word)
  | call (t : Word)

def run (h : V → V) (x : V) : Word → V
  | .var => x
  | .zero => 0
  | .one => 1
  | .succ t => flip3 (run h x t)
  | .call t => h (run h x t)

theorem invariant (x : V) (t : Word) :
    holds (run (channel 0) x t) (run (channel 1) x t) (run (channel 2) x t) = true := by
  induction t with
  | var => exact starts x
  | zero => exact starts 0
  | one => exact starts 1
  | succ _ ih => exact swap_preserves _ _ _ ih
  | call _ ih => exact channel_preserves _ _ _ ih

theorem hitting (x : V) (t : Word) : ∃ i, run (channel i) x t = i := by
  rcases covered _ _ _ (invariant x t) with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

def trial (g c z : V) : V := if z = 2 then 0 else if z = 1 then g else c

def Hits (H : V → V → Prop) :=
  ∀ t : Word, ∃ g c, H g c ∧ run (trial g c) 2 t = g

def testZero := Word.succ (.call (.call (.succ (.call .var))))
def testTwo := Word.succ (.call (.call (.call (.succ (.call .var)))))
def testOne := Word.succ (.call (.succ (.call (.succ (.call .var)))))

theorem only_zero : ∀ g c, run (trial g c) 2 testZero = g → g = 0 ∧ c = 1 := by decide
theorem only_one : ∀ g c, run (trial g c) 2 testOne = g → g = 1 ∧ c = 0 := by decide
theorem only_two : ∀ g c, run (trial g c) 2 testTwo = g → g = 2 ∧ c = 2 := by decide

theorem exact_hitting (H : V → V → Prop) : Hits H ↔ ∀ i, H i (flip3 i) := by
  constructor
  · intro h i
    obtain ⟨a,b,h0,e0⟩ := h testZero
    obtain ⟨d,e,h1,e1⟩ := h testOne
    obtain ⟨k,l,h2,e2⟩ := h testTwo
    obtain ⟨rfl,rfl⟩ := only_zero a b e0
    obtain ⟨rfl,rfl⟩ := only_one d e e1
    obtain ⟨rfl,rfl⟩ := only_two k l e2
    rcases (by decide : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2) i with rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
  · intro h t
    obtain ⟨i,hi⟩ := hitting 2 t
    exact ⟨i,flip3 i,h i,hi⟩

def term (outside : Bool) : Word → T
  | .var => X
  | .zero => Z
  | .one => O
  | .succ t => S (term outside t)
  | .call t =>
    let z := term outside t
    if outside then F X z X else F z (S Z) z

theorem only_var (outside : Bool) (t : Word) :
    ∀ i ∈ Term.varOccurrences (term outside t), i = 0 := by
  induction t with
  | var => simp [term,X,Term.varOccurrences]
  | zero => simp [term,Z,atom,Term.varOccurrences]
  | one => simp [term,O,atom,Term.varOccurrences]
  | succ t ih => simpa [term,S,Term.varOccurrences] using ih
  | call t ih =>
    cases outside <;> intro i hi <;> simp [term,F,X,S,Z,atom,Term.varOccurrences] at hi
    · exact ih _ hi
    · rcases hi with h|h|h
      · exact h
      · exact ih _ h
      · exact h

theorem valid_inputs (t : Word) :
    Legal (rules (term false t) Z) ∧ Legal (rules Z (term true t)) := by
  have k := only_var false t
  have l := only_var true t
  simp only [Legal,varOccurs_iff_mem_varOccurrences]
  simp [rules,left,right,F,S,Z,X,atom,Term.varOccurrences]
  exact ⟨k,l⟩

def op (f : V → V → V → V) : SymbolInterp Nat V where
  op
    | 0,[] => 0
    | 1,[] => 1
    | 2,[x] => flip3 x
    | 3,[x,y,z] => f x y z
    | _,_ => 2

theorem eval (outside : Bool) (t : Word) (ρ : Nat → V) (f : V → V → V → V) :
    (op f).eval ρ (term outside t) =
    run (if outside then fun v => f (ρ 0) v (ρ 0) else fun v => f v 1 v) (ρ 0) t := by
  induction t with
  | var => rfl
  | zero => rfl
  | one => rfl
  | succ t ih => exact congrArg flip3 ih
  | call t ih =>
    cases outside
    · exact congrArg (fun v => f v 1 v) ih
    · exact congrArg (fun v => f (ρ 0) v (ρ 0)) ih

def diagTable (t : Word) (i a b c : V) : V :=
  if a = c ∧ b = 1 then channel i a
  else if a = b ∧ b = c then run (channel i) a t else 0

theorem diag_op (t : Word) (i : V) :
    (fun x => diagTable t i x 1 x) = channel i := by
  funext x; simp [diagTable]

theorem diag_eq {t : Word} {i : V} (h : run (channel i) 1 t = i) (x : V) :
    diagTable t i x x x = run (channel i) x t := by
  by_cases e : x = 1
  · subst x; simp [diagTable,h,channel]
  · simp [diagTable,e]

theorem diag_curve (t : Word) (i : V) :
    ∀ x, diagTable t i (flip3 x) 1 x = 0 := by
  intro x
  have hx := (by decide : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2) x
  rcases hx with rfl|rfl|rfl <;> rfl

theorem left_words (t : Word) :
    ∃ i, Separates (op (diagTable t i)) (fun _ => 0) (term false t) Z := by
  obtain ⟨i,hi⟩ := hitting 1 t
  refine ⟨i,?_,?_⟩
  · intro r hr ρ
    simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · change diagTable t i (ρ 0) (ρ 0) (ρ 0) = (op _).eval ρ (term false t)
      rw [eval]
      simp only [Bool.false_eq_true,if_false,diag_op]
      exact diag_eq hi _
    · exact diag_curve t i (ρ 0)
  · exact (by decide : flip3 0 ≠ flip3 (flip3 0))

def vertical (i x z : V) := if x = 2 then channel i z else 0

def curveTable (t : Word) (i a b c : V) : V :=
  if a = c then vertical i a b
  else if a = flip3 c ∧ b = 1 then run (vertical i c) c t else 0

theorem curve_op (t : Word) (i x : V) :
    (fun z => curveTable t i x z x) = vertical i x := by
  funext z;simp [curveTable]

theorem curve_diag (t : Word) (i : V) :
    ∀ x, curveTable t i x x x = 0 := by
  intro x
  have hx := (by decide : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2) x
  rcases hx with rfl|rfl|rfl <;> rfl

theorem curve_eq {t : Word} {i : V} (h : run (channel i) 2 t = i) (x : V) :
    curveTable t i (flip3 x) 1 x = run (vertical i x) x t := by
  have hx := (by decide : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2) x
  rcases hx with rfl|rfl|rfl
  · rfl
  · rfl
  · exact h.symm

theorem right_words (t : Word) :
    ∃ i, Separates (op (curveTable t i)) (fun _ => 0) Z (term true t) := by
  obtain ⟨i,hi⟩ := hitting 2 t
  refine ⟨i,?_,?_⟩
  · intro r hr ρ
    simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact curve_diag t i (ρ 0)
    · change curveTable t i (flip3 (ρ 0)) 1 (ρ 0) = (op _).eval ρ (term true t)
      rw [eval]
      simp only [if_true,curve_op]
      exact curve_eq hi _
  · exact (by decide : flip3 0 ≠ flip3 (flip3 0))

theorem both (t : Word) :
    (UNconv (rules (term false t) Z) ∧ UNred (rules (term false t) Z)) ∧
    (UNconv (rules Z (term true t)) ∧ UNred (rules Z (term true t))) := by
  obtain ⟨_,l⟩ := left_words t
  obtain ⟨_,r⟩ := right_words t
  exact ⟨by_model l (valid_inputs t).1,by_model r (valid_inputs t).2⟩

def chain : Nat → Word
  | 0 => .var
  | n+1 => .call (chain n)

def rhs (n : Nat) : T := term false (.succ (chain n))

def binary : SymbolInterp Nat Bool where
  op
    | 1,[] => true
    | 2,[a] => !a
    | 3,[a,_,c] => if a = c then !a else false
    | _,_ => false

theorem binary_even (n : Nat) (ρ : Nat → Bool) :
    binary.eval ρ (term false (chain (2*n))) = ρ 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    simp [chain,term,F,S,Z,atom,binary,SymbolInterp.eval,SymbolInterp.evalList] at ih ⊢
    exact ih

theorem even_model (n : Nat) :
    Separates binary (fun _ => false) (rhs (2*n)) Z := by
  refine ⟨?_,?_⟩
  · intro r hr ρ
    simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · change (if ρ 0 = ρ 0 then !(ρ 0) else false) =
        !(binary.eval ρ (term false (chain (2*n))))
      rw [if_pos rfl,binary_even]
    · change (if (!(ρ 0)) = ρ 0 then _ else false) = false
      cases h : ρ 0 <;> rfl
  · exact (by decide : (!false) ≠ (!(!false)))

variable {M : Type*}
def col (I : SymbolInterp Nat M) (x : M) :=
  I.op 3 [x,ForcedFixedPoint.u I,x]

def iterate (f : M → M) (u : M) : Nat → M
  | 0 => u
  | n+1 => f (iterate f u n)

theorem chain_eval (I : SymbolInterp Nat M) (ρ : Nat → M) (n : Nat) :
    I.eval ρ (term false (chain n)) = iterate (col I) (ρ 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change col I (I.eval ρ (term false (chain n))) = _
    exact congrArg (col I) ih

theorem odd_return {f : M → M} {u o : M} (a : f u = o) (b : f o = o ∨ f o = u)
    (n : Nat) : iterate f u (2*n+1) = o := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [Nat.mul_succ]
    change f (f (iterate f u (2*n+1))) = o
    rw [ih]
    rcases b with h|h
    · rw [h,h]
    · rw [h,a]

open ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint (s z u)

theorem separate_values {I : SymbolInterp Nat M} {ρ : Nat → M} {a : T}
    (h : Separates I ρ a Z) : z I ≠ u I ∧ u I ≠ s I (u I) := by
  have n : u I ≠ s I (u I) := by
    simpa only [u,s,z,S,Z,atom,SymbolInterp.eval,SymbolInterp.evalList] using h.2
  exact ⟨fun e => n (congrArg (s I) e),n⟩

theorem odd_third {I : SymbolInterp Nat M} {ρ : Nat → M} {n : Nat}
    (h : Separates I ρ (rhs (2*n+1)) Z) : ∃ w, w ≠ z I ∧ w ≠ u I := by
  have e := h.1 (left (rhs (2*n+1))) (by simp [rules]) (fun _ => u I)
  change col I (u I) = s I (I.eval (fun _ => u I) (term false (chain (2*n+1)))) at e
  rw [chain_eval] at e
  obtain ⟨ne,diff⟩ := separate_values h
  by_contra! none
  have two (w : M) : w = z I ∨ w = u I := or_iff_not_imp_left.mpr (none w)
  rcases two (col I (u I)) with hz|hu
  · have eq := odd_return hz (two (col I (z I))) n
    rw [eq,hz] at e
    exact ne e
  · have eq (k : Nat) : iterate (col I) (u I) k = u I := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate,ih,hu]
    rw [eq,hu] at e
    exact diff e

theorem at_least_two [Fintype M] {I : SymbolInterp Nat M} {ρ : Nat → M} {n : Nat}
    (h : Separates I ρ (rhs n) Z) : 2 ≤ Fintype.card M := by
  classical
  have ne := (separate_values h).1
  have e : ({z I,u I} : Finset M).card = 2 := by simp [ne]
  rw [← e]
  exact Finset.card_le_univ _

theorem odd_lower [Fintype M] {I : SymbolInterp Nat M} {ρ : Nat → M} {n : Nat}
    (h : Separates I ρ (rhs (2*n+1)) Z) : 3 ≤ Fintype.card M := by
  classical
  have ne := (separate_values h).1
  obtain ⟨w,wo,wu⟩ := odd_third h
  have e : ({w,z I,u I} : Finset M).card = 3 := by simp [wo,wu,ne]
  rw [← e]
  exact Finset.card_le_univ _

theorem three_model (n : Nat) :
    ∃ i, Separates (op (diagTable (.succ (chain n)) i)) (fun _ => 0) (rhs n) Z :=
  left_words _

end ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords

#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.V
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.channel
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.holds
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.starts
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.swap_preserves
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.channel_preserves
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.covered
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.Word
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.run
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.invariant
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.hitting
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.trial
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.Hits
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.testZero
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.testTwo
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.testOne
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.only_zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.only_one
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.only_two
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.exact_hitting
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.term
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.only_var
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.valid_inputs
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.op
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.eval
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.diagTable
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.diag_op
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.diag_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.diag_curve
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.left_words
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.vertical
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.curveTable
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.curve_op
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.curve_diag
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.curve_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.right_words
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.both
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.chain
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.rhs
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.binary
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.binary_even
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.even_model
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.col
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.iterate
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.chain_eval
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.odd_return
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.separate_values
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.odd_third
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.at_least_two
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.odd_lower
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.three_model
