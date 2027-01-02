import ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation

set_option autoImplicit false

/-!
# Partial Boolean evaluation for the two tested patterns

None is the third value. A strict interpretation never recovers a Boolean
result from an undefined argument. Hence information on the two Boolean
inputs of each pattern increases during iteration.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation
open ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation

abbrev V := Option Bool
abbrev Grid := Bool → Bool → V

def Refines (p q : Grid) : Prop := ∀ i j, p i j ≠ none → p i j = q i j
def neg (x : V) := x.map Bool.not

def atF (p : Grid) (l r : V) : V → V → V → V
  | some x,some y,some z =>
    if x = y ∧ y = z then p false x else
    if x = !z ∧ y = true then p true z else none
  | none,none,none => l
  | none,some true,none => r
  | _,_,_ => none

def build (p : Grid) (l r : V) : SymbolInterp Nat V where
  op
    | 0,[] => some false
    | 1,[] => some true
    | 2,[x] => neg x
    | 3,[x,y,z] => atF p l r x y z
    | _,_ => none

def strict (p : Grid) := build p none none
def val (p : Grid) (x : V) (t : T) := (strict p).eval (fun _ => x) t

theorem propagates_none (p : Grid) (f : Nat) (xs : List V) (m : none ∈ xs) :
    (strict p).op f xs = none := by
  simp only [strict,build]
  split
  · simp at m
  · simp at m
  · simp at m
    subst_vars
    rfl
  · rename_i x y z
    cases x <;> cases y <;> cases z <;> simp [atF] at m ⊢
    rename_i b
    cases b <;> rfl
  · rfl

theorem op_same {p q : Grid} (le : Refines p q) (f : Nat) (xs : List V)
    (l r : V) (someVal : (strict p).op f xs ≠ none) :
    (strict p).op f xs = (build q l r).op f xs := by
  have clean : none ∉ xs := fun m => someVal (propagates_none p f xs m)
  simp only [strict,build] at someVal ⊢
  split <;> try rfl
  rename_i x y z
  cases x <;> cases y <;> cases z <;> try simp at clean
  simp only [atF] at someVal ⊢
  split
  · rename_i he
    rw [if_pos he] at someVal
    exact le _ _ someVal
  · rename_i he
    rw [if_neg he] at someVal
    split
    · rename_i he'
      rw [if_pos he'] at someVal
      exact le _ _ someVal
    · rename_i he'
      rw [if_neg he'] at someVal

theorem val_same {p q : Grid} (le : Refines p q) (x : V) (t : T)
    (l r : V) (known : val p x t ≠ none) :
    val p x t = (build q l r).eval (fun _ => x) t := by
  unfold val at *
  induction t using Term.rec' with
  | hvar => rfl
  | happ f xs ih =>
    simp only [SymbolInterp.eval_app,SymbolInterp.evalList_eq_map] at known ⊢
    have eq : xs.map ((strict p).eval (fun _ => x)) =
        xs.map ((build q l r).eval (fun _ => x)) := by
      apply List.map_congr_left
      intro a ma
      apply ih a ma
      exact fun e => known (propagates_none p _ _ (List.mem_map.mpr ⟨a,ma,e⟩))
    rw [← eq]
    exact op_same le _ _ l r known

theorem var_none {t : T} (h : VarOccurs 0 t) (p : Grid) : val p none t = none := by
  unfold val
  induction h with
  | here => rfl
  | arg m _ ih =>
    rw [SymbolInterp.eval_app,SymbolInterp.evalList_eq_map]
    exact propagates_none p _ _ (List.mem_map.mpr ⟨_,m,ih⟩)

def update (a b : T) (p : Grid) : Grid :=
  fun i j => val p (some j) (if i then b else a)

def iterate (a b : T) : Nat → Grid
  | 0 => fun _ _ => none
  | n+1 => update a b (iterate a b n)

theorem improves (a b : T) (n : Nat) : Refines (iterate a b n) (iterate a b (n+1)) := by
  induction n with
  | zero => intro i j h;exact (h rfl).elim
  | succ n ih =>
    intro i j h
    exact val_same ih _ _ none none h

def bit (v : V) : Nat := if v = none then 0 else 1

def score (p : Grid) :=
  bit (p false false) + bit (p false true) + bit (p true false) + bit (p true true)

theorem bit_refines {x y : V} (h : x ≠ none → x = y) :
    bit x ≤ bit y ∧ (bit x = bit y → x = y) := by
  cases x <;> cases y <;> simp_all [bit]

theorem progress {p q : Grid} (h : Refines p q) : p = q ∨ score p < score q := by
  have a := bit_refines (h false false)
  have b := bit_refines (h false true)
  have c := bit_refines (h true false)
  have d := bit_refines (h true true)
  by_cases diff : score p < score q
  · exact .inr diff
  left
  unfold score at diff
  funext i j
  cases i <;> cases j
  · exact a.2 (by omega)
  · exact b.2 (by omega)
  · exact c.2 (by omega)
  · exact d.2 (by omega)

theorem fixed (a b : T) : update a b (iterate a b 4) = iterate a b 4 := by
  have inc : ∀ n, iterate a b n ≠ iterate a b (n+1) →
      score (iterate a b n) < score (iterate a b (n+1)) :=
    fun n h => (progress (improves a b n)).resolve_left h
  have lb : ∀ n, iterate a b n ≠ iterate a b (n+1) → n < score (iterate a b (n+1)) := by
    intro n
    induction n with
    | zero => intro h;exact Nat.lt_of_le_of_lt (Nat.zero_le _) (inc 0 h)
    | succ n ih =>
      intro h
      have pre : iterate a b n ≠ iterate a b (n+1) :=
        fun e => h (congrArg (update a b) e)
      exact Nat.lt_of_le_of_lt (ih pre) (inc _ h)
  have high (p : Grid) : score p ≤ 4 := by
    have each (x : V) : bit x ≤ 1 := by unfold bit;split <;> omega
    unfold score
    have := each (p false false)
    have := each (p false true)
    have := each (p true false)
    have := each (p true true)
    omega
  by_contra fail
  exact (Nat.not_lt_of_ge (high _)) (lb 4 (Ne.symm fail))

def fits (a b : T) (p : Grid) (l r : V) : Prop :=
  ∀ x, atF p l r x x x = (build p l r).eval (fun _ => x) a ∧
    atF p l r (neg x) (some true) x = (build p l r).eval (fun _ => x) b

theorem by_fit {a b : T} {p : Grid} {l r : V} (hv : Legal (rules a b)) (eq : fits a b p l r) :
    UNconv (rules a b) ∧ UNred (rules a b) := by
  apply by_model (I := build p l r) (ρ := fun _ => none) _ hv
  refine ⟨?_,?_⟩
  · intro w hw ρ
    simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · change (build p l r).eval ρ (F X X X) = (build p l r).eval ρ a
      rw [evaluate_unary _ ρ (unary hv).1]
      exact (eq (ρ 0)).1
    · change (build p l r).eval ρ (F (S X) (S Z) X) = (build p l r).eval ρ b
      rw [evaluate_unary _ ρ (unary hv).2]
      exact (eq (ρ 0)).2
  · exact (by decide : neg (some false) ≠ neg (neg (some false)))

theorem at_diag (p : Grid) (l r : V) (x : Bool) :
    atF p l r (some x) (some x) (some x) = p false x := by cases x <;> rfl

theorem at_curve (p : Grid) (l r : V) (x : Bool) :
    atF p l r (neg (some x)) (some true) (some x) = p true x := by cases x <;> rfl

theorem respects {t : T} (h : ¬ Uses t) (p : Grid) (l r x : V) :
    (build p l r).eval (fun _ => x) t = val p x t := by
  apply independent _ _ _ h
  intro f ne xs
  simp only [strict,build]
  split <;> first | rfl | contradiction

theorem no_var {t : T} (h : Unary t) (m : ¬ VarOccurs 0 t) : Ground t :=
  fun _ occ => m ((h _ occ) ▸ occ)

theorem closed_value (p : Grid) (x : V) {t : T} (g : Ground t) :
    val p x t = val p none t := by
  unfold val
  induction t using Term.rec' with
  | hvar y => exact (g _ .here).elim
  | happ f xs ih =>
    simp only [SymbolInterp.eval_app,SymbolInterp.evalList_eq_map]
    congr 1
    exact List.map_congr_left (fun a m => ih a m (g.of_arg m))

theorem fill_right {t : T} (u : Unary t) (p : Grid) (x : V) :
    (build p none (val p none t)).eval (fun _ => x) t = val p x t := by
  by_cases e : val p none t = none
  · rw [e]; rfl
  · have g := no_var u (fun v => e (var_none v p))
    exact (val_same (p := p) (q := p) (fun _ _ _ => rfl) x t _ _
      (by rwa [closed_value p x g])).symm

theorem fill_left {t : T} (u : Unary t) (p : Grid) (x : V) :
    (build p (val p none t) none).eval (fun _ => x) t = val p x t := by
  by_cases e : val p none t = none
  · rw [e]; rfl
  · have g := no_var u (fun v => e (var_none v p))
    exact (val_same (p := p) (q := p) (fun _ _ _ => rfl) x t _ _
      (by rwa [closed_value p x g])).symm

theorem finish {a b : T} {l r : V} (hv : Legal (rules a b)) (p : Grid)
    (ok : update a b p = p) (ea : l = val p none a) (eb : r = val p none b)
    (left_ok : ∀ x, (build p l r).eval (fun _ => x) a = val p x a)
    (right_ok : ∀ x, (build p l r).eval (fun _ => x) b = val p x b) :
    UNconv (rules a b) ∧ UNred (rules a b) := by
  apply by_fit (p := p) (l := l) (r := r) hv
  intro x
  rw [left_ok,right_ok]
  cases x with
  | none => exact ⟨ea,eb⟩
  | some i =>
    rw [at_diag,at_curve]
    exact ⟨(congrFun (congrFun ok false) i).symm,(congrFun (congrFun ok true) i).symm⟩

theorem both_use_variable {a b : T} (hv : Legal (rules a b))
    (ha : VarOccurs 0 a) (hb : VarOccurs 0 b) :
    UNconv (rules a b) ∧ UNred (rules a b) :=
  finish hv _ (fixed a b) (var_none ha _).symm (var_none hb _).symm
    (fun _ => rfl) (fun _ => rfl)

theorem free_left {a b : T} (hv : Legal (rules a b)) (ha : ¬ Uses a)
    (use : VarOccurs 0 a) : UNconv (rules a b) ∧ UNred (rules a b) :=
  finish hv _ (fixed a b) (var_none use _).symm rfl (respects ha _ _ _)
    (fill_right (unary hv).2 _)

theorem free_right {a b : T} (hv : Legal (rules a b)) (hb : ¬ Uses b)
    (use : VarOccurs 0 b) : UNconv (rules a b) ∧ UNred (rules a b) :=
  finish hv _ (fixed a b) rfl (var_none use _).symm (fill_left (unary hv).1 _)
    (respects hb _ _ _)

theorem remaining {a b : T} (hv : Legal (rules a b)) (bad : ¬ UNconv (rules a b)) :
    (Ground a ∧ ¬ Uses a ∧ Uses b) ∨ (Ground b ∧ ¬ Uses b ∧ Uses a) := by
  by_cases ha : Uses a <;> by_cases hb : Uses b
  · exact (bad (same_occurrence hv (iff_of_true ha hb)).1).elim
  · exact .inr ⟨no_var (unary hv).2 (fun v => bad (free_right hv hb v).1),hb,ha⟩
  · exact .inl ⟨no_var (unary hv).1 (fun v => bad (free_left hv ha v).1),ha,hb⟩
  · exact (bad (same_occurrence hv (iff_of_false ha hb)).1).elim

end ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue

#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.V
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.Grid
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.Refines
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.neg
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.atF
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.build
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.strict
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.val
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.propagates_none
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.op_same
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.val_same
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.var_none
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.update
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.iterate
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.improves
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.bit
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.score
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.bit_refines
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.progress
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.fixed
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.fits
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.by_fit
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.at_diag
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.at_curve
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.respects
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.no_var
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.closed_value
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.fill_right
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.fill_left
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.finish
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.both_use_variable
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.free_left
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.free_right
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.remaining
