import ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue

set_option autoImplicit false

/-!
# Two residual shapes in the ranked four-symbol language

An auxiliary successor has values 1,2,2. Its square is constant.
This argument addresses uniqueness. It does not assert that the same
table also works with the prescribed transposition.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation
open ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation

def O : T := atom 1

inductive Grammar : T → Prop where
  | var : Grammar X
  | zero : Grammar Z
  | one : Grammar O
  | next {a} : Grammar a → Grammar (S a)
  | call {a b c} : Grammar a → Grammar b → Grammar c → Grammar (F a b c)

def Outer (t : T) : Prop := ∃ x y z, t = S (F x y z)

def suc (x : Fin 3) : Fin 3 := if x = 0 then 1 else 2

def pick (l r a b c : Fin 3) := if a = b ∧ b = c then l else r

def tab (l r : Fin 3) : SymbolInterp Nat (Fin 3) where
  op
    | 0,[] => 0
    | 1,[] => 1
    | 2,[x] => suc x
    | 3,[a,b,c] => pick l r a b c
    | _,_ => 2

def constant (l r : Fin 3) (a : T) (v : Fin 3) : Prop :=
  ∀ ρ, (tab l r).eval ρ a = v

variable {a b : T}

theorem curve_value (l r x : Fin 3) : pick l r (suc x) (suc 0) x = r := by
  have no : ¬ (suc x = suc 0 ∧ suc 0 = x) := by
    rintro ⟨e,h⟩;subst x;revert e;decide
  exact if_neg no

theorem solve (hv : Legal (rules a b)) {l r} (ha : constant l r a l)
    (hb : constant l r b r) : UNconv (rules a b) ∧ UNred (rules a b) := by
  apply by_model (I := tab l r) (ρ := fun _ => 0) _ hv
  refine ⟨?_,?_⟩
  · intro w hw ρ
    simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · change pick l r (ρ 0) (ρ 0) (ρ 0) = (tab l r).eval ρ a
      rw [ha ρ];exact if_pos ⟨rfl,rfl⟩
    · change pick l r (suc (ρ 0)) (suc 0) (ρ 0) = (tab l r).eval ρ b
      rw [hb ρ];exact curve_value l r _
  · exact (by decide : suc 0 ≠ suc (suc 0))

theorem fixed_free (g : Ground a) (free : ¬ Uses a) :
    ∃ v, (∀ l r, constant l r a v) ∧ (v = 0 → Grammar a → a = Z) := by
  let e : T → Fin 3 := (tab 0 0).eval (fun _ : Nat => 0)
  have eq (l r) : constant l r a (e a) := by
    intro ρ
    rw [independent (tab l r) (tab 0 0) (by
      intro f h xs
      simp only [tab]
      split <;> first | rfl | contradiction) free ρ]
    clear free
    unfold e
    induction a using Term.rec' with
    | hvar x => exact (g _ .here).elim
    | happ f xs ih =>
      simp only [SymbolInterp.eval_app,SymbolInterp.evalList_eq_map]
      congr 1
      exact List.map_congr_left (fun x m => ih _ m (g.of_arg m))
  refine ⟨_,eq,?_⟩
  intro zero gram
  cases gram with
  | var => exact (g _ .here).elim
  | zero => rfl
  | one => exact (by decide : (1 : Fin 3) ≠ 0) zero |>.elim
  | @next x _ =>
    change suc (e x) = 0 at zero
    unfold suc at zero
    split at zero <;> contradiction
  | call => exact (free ⟨_,.refl _⟩).elim

theorem used_child (h : Uses (S a)) : Uses a := by
  obtain ⟨xs,sub⟩ := h
  change Subterm _ (.app 2 [a]) at sub
  cases sub with
  | arg m s =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,s⟩

theorem output (g : Grammar a) (h : Uses a) (v : Fin 3)
    (allowed : v = 0 → ¬ Outer a) :
    ∃ w, constant w v a w ∧ constant v w a w := by
  cases g with
  | var => obtain ⟨_,e⟩ := h;cases e
  | zero =>
    obtain ⟨_,e⟩ := h
    change Subterm _ (.app 0 []) at e
    cases e with | arg m _ => simp at m
  | one =>
    obtain ⟨_,e⟩ := h
    change Subterm _ (.app 1 []) at e
    cases e with | arg m _ => simp at m
  | @call x y z _ _ _ =>
    have p : constant v v (F x y z) v := by
      intro ρ
      change pick v v _ _ _ = v
      simp [pick]
    exact ⟨v,p,p⟩
  | @next t gt =>
    have child := used_child h
    cases gt with
    | var => obtain ⟨_,e⟩ := child;cases e
    | zero =>
      obtain ⟨_,e⟩ := child
      change Subterm _ (.app 0 []) at e
      cases e with | arg m _ => simp at m
    | one =>
      obtain ⟨_,e⟩ := child
      change Subterm _ (.app 1 []) at e
      cases e with | arg m _ => simp at m
    | @next u _ =>
      have two : ∀ x : Fin 3, suc (suc x) = 2 := by decide
      exact ⟨2,fun _ => two _,fun _ => two _⟩
    | @call x y z _ _ _ =>
      have nz : v ≠ 0 := fun e => allowed e ⟨x,y,z,rfl⟩
      have both (l r) (hl : l ≠ 0) (hr : r ≠ 0) : constant l r (S (F x y z)) 2 := by
        intro ρ
        change suc (pick l r _ _ _) = 2
        apply if_neg
        unfold pick
        split <;> assumption
      exact ⟨2,both _ _ (by decide) nz,both _ _ nz (by decide)⟩

theorem residual (hv : Legal (rules a b)) (ga : Grammar a) (gb : Grammar b)
    (bad : ¬ UNconv (rules a b)) :
    (a = Z ∧ Outer b) ∨ (b = Z ∧ Outer a) := by
  rcases StrictThreeValue.remaining hv bad with ⟨cl,f,h⟩ | ⟨cl,f,h⟩
  · left
    obtain ⟨v,all,shape⟩ := fixed_free cl f
    by_contra no
    obtain ⟨w,_,r⟩ := output gb h v (fun e o => no ⟨shape e ga,o⟩)
    exact bad (solve hv (all v w) r).1
  · right
    obtain ⟨v,all,shape⟩ := fixed_free cl f
    by_contra no
    obtain ⟨w,l,_⟩ := output ga h v (fun e o => no ⟨shape e gb,o⟩)
    exact bad (solve hv l (all w v)).1

end ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual

#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.O
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.Grammar
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.Outer
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.suc
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.pick
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.tab
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.constant
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.curve_value
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.solve
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.fixed_free
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.used_child
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.output
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.residual
