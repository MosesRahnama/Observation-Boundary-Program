import ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint

set_option autoImplicit false

/-!
# Two uniform constructions for the three-argument equations

All right sides use at most the variable of their own rule. If both
mention F, a common fixed point absorbs both values. If neither does,
assigning the two prescribed parts of the table is independent.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation

variable {a b : T} {M : Type}

def Uses (t : T) : Prop := ∃ xs, Subterm (.app 3 xs) t
def Unary (t : T) : Prop := ∀ x, VarOccurs x t → x = 0

theorem unary (h : Legal (rules a b)) : Unary a ∧ Unary b := by
  constructor
  · intro x occ
    have m := h (left a) (by simp [rules]) x occ
    simpa [left,F,X,varOccurs_iff_mem_varOccurrences,Term.varOccurrences] using m
  · intro x occ
    have m := h (right b) (by simp [rules]) x occ
    simpa [right,F,X,S,Z,atom,varOccurs_iff_mem_varOccurrences,Term.varOccurrences] using m

theorem evaluate_unary (I : SymbolInterp Nat M) (ρ : Nat → M) (u : Unary a) :
    I.eval ρ a = I.eval (fun _ => ρ 0) a := by
  induction a using Term.rec' with
  | hvar x =>
    have e := u x .here
    exact congrArg ρ e
  | happ f xs ih =>
    simp only [SymbolInterp.eval_app,SymbolInterp.evalList_eq_map]
    congr 1
    exact List.map_congr_left (fun a m => ih a m (fun i p => u _ (.arg m p)))

theorem not_child {f : Nat} {xs : List T} (h : ¬ Uses (.app f xs)) (m : a ∈ xs) :
    ¬ Uses a := by
  rintro ⟨ys,s⟩
  exact h ⟨ys,.arg m s⟩

theorem independent (I K : SymbolInterp Nat M)
    (agree : ∀ f, f ≠ 3 → ∀ xs, I.op f xs = K.op f xs) (h : ¬ Uses a)
    (ρ : Nat → M) : I.eval ρ a = K.eval ρ a := by
  induction a using Term.rec' with
  | hvar => rfl
  | happ f xs ih =>
    have ne : f ≠ 3 := by intro e;subst f;exact h ⟨xs,.refl _⟩
    rw [SymbolInterp.eval_app,SymbolInterp.eval_app,agree _ ne,
      SymbolInterp.evalList_eq_map,SymbolInterp.evalList_eq_map]
    congr 1
    exact List.map_congr_left (fun t m => ih _ m (not_child h m))

def flip3 (x : Fin 3) : Fin 3 := if x = 0 then 1 else if x = 1 then 0 else 2

def sink : SymbolInterp Nat (Fin 3) where
  op
    | 0,[] => 0
    | 1,[] => 1
    | 2,[x] => flip3 x
    | _,_ => 2

theorem sink_head (xs : List (Fin 3)) : sink.op 3 xs = 2 := by
  cases xs <;> rfl

theorem propagates (f : Nat) (xs : List (Fin 3)) (m : 2 ∈ xs) :
    sink.op f xs = 2 := by
  simp only [sink]
  split <;> simp_all [flip3]
  subst_vars
  decide

theorem absorbing (ρ : Nat → Fin 3) (h : Uses a) : sink.eval ρ a = 2 := by
  obtain ⟨xs,sub⟩ := h
  induction sub with
  | refl => exact sink_head _
  | @arg w f ts m _ ih =>
    rw [SymbolInterp.eval_app,SymbolInterp.evalList_eq_map]
    exact propagates _ _ (List.mem_map.mpr ⟨w,m,ih⟩)

theorem both_certificate (ha : Uses a) (hb : Uses b) :
    Separates sink (fun _ => 0) a b := by
  constructor
  · intro r hr ρ
    simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact (sink_head _).trans (absorbing ρ ha).symm
    · exact (sink_head _).trans (absorbing ρ hb).symm
  · simp only [S,Z,atom,SymbolInterp.eval_app,SymbolInterp.evalList_cons,SymbolInterp.evalList_nil]
    exact (by decide : flip3 0 ≠ flip3 (flip3 0))

def base : SymbolInterp Nat Bool where
  op
    | 0,[] => false
    | 1,[] => true
    | 2,[x] => !x
    | _,_ => false

def interp (a b : T) : SymbolInterp Nat Bool where
  op f xs :=
    if f = 3 then
      match xs with
      | [x,y,z] =>
        if x = y ∧ y = z then base.eval (fun _ => x) a else base.eval (fun _ => z) b
      | _ => false
    else base.op f xs

theorem omits {t : T} (h : ¬ Uses t) (ρ : Nat → Bool) :
    (interp a b).eval ρ t = base.eval ρ t :=
  independent _ _ (fun f ne xs => by simp [interp,ne]) h ρ

theorem interpolation (hv : Legal (rules a b)) (ha : ¬ Uses a) (hb : ¬ Uses b) :
    Separates (interp a b) (fun _ => false) a b := by
  constructor
  · intro r hr ρ
    simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · change (interp a b).eval ρ (F X X X) = (interp a b).eval ρ a
      rw [omits ha, evaluate_unary _ ρ (unary hv).1]
      simp [F,X,interp]
    · change (interp a b).eval ρ (F (S X) (S Z) X) = (interp a b).eval ρ b
      rw [omits hb, evaluate_unary _ ρ (unary hv).2]
      cases e : ρ 0 <;> simp [F,X,S,Z,atom,interp,base,e]
  · exact (by decide : (!false) ≠ (!(!false)))

theorem same_occurrence (hv : Legal (rules a b)) (h : Uses a ↔ Uses b) :
    UNconv (rules a b) ∧ UNred (rules a b) := by
  by_cases ha : Uses a
  · exact by_model (both_certificate ha (h.mp ha)) hv
  · exact by_model (interpolation hv ha (fun b => ha (h.mpr b))) hv

end ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation

#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.Uses
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.Unary
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.unary
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.evaluate_unary
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.not_child
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.independent
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.flip3
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.sink
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.sink_head
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.propagates
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.absorbing
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.both_certificate
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.base
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.interp
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.omits
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.interpolation
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.same_occurrence
