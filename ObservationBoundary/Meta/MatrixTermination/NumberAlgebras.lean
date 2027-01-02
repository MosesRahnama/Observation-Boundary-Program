/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.ExpTwoVariables
import ObservationBoundary.Meta.MatrixTermination.FixedDimensionReduction

set_option autoImplicit false

/-!
# Algebras on the natural numbers and one-variable terms

An algebra gives each symbol a function on the natural numbers from a bound `c` on that is strictly monotone
in each argument. It is exponential if addition, multiplication and exponentiation define its functions. An
algebra that orients a rule shows that the rule terminates. The file also has terms in one variable with their
codes and their functions, and lists of such terms under a binary symbol. Each argument of such a list has its
own variable, so an orientation of two lists compares the arguments one by one.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Filter

/-! ## Algebras -/

section Algebras

/-- The functions of `n` natural numbers that are defined by addition, multiplication and exponentiation. -/
inductive IsExpN {n : ℕ} : ((Fin n → ℕ) → ℕ) → Prop
  | proj (i : Fin n) : IsExpN fun x => x i
  | const (c : ℕ) : IsExpN fun _ => c
  | add {e₁ e₂ : (Fin n → ℕ) → ℕ} : IsExpN e₁ → IsExpN e₂ → IsExpN fun x => e₁ x + e₂ x
  | mul {e₁ e₂ : (Fin n → ℕ) → ℕ} : IsExpN e₁ → IsExpN e₂ → IsExpN fun x => e₁ x * e₂ x
  | pow {e₁ e₂ : (Fin n → ℕ) → ℕ} : IsExpN e₁ → IsExpN e₂ → IsExpN fun x => e₁ x ^ e₂ x

theorem IsExpN.two {e : (Fin 2 → ℕ) → ℕ} (h : IsExpN e) : IsExp2 fun x y => e ![x, y] := by
  induction h with
  | proj i =>
    exact match i with
      | 0 => IsExp2.fst
      | 1 => IsExp2.snd
  | const c => exact .const c
  | add _ _ h1 h2 => exact h1.add h2
  | mul _ _ h1 h2 => exact h1.mul h2
  | pow _ _ h1 h2 => exact h1.pow h2

theorem IsExpN.one {e : (Fin 1 → ℕ) → ℕ} (h : IsExpN e) : IsExp fun x => e fun _ => x := by
  induction h with
  | proj i => exact .id
  | const c => exact .const c
  | add _ _ h1 h2 => exact h1.add h2
  | mul _ _ h1 h2 => exact h1.mul h2
  | pow _ _ h1 h2 => exact h1.pow h2

theorem IsExp2.toN {e : ℕ → ℕ → ℕ} (h : IsExp2 e) : IsExpN fun v : Fin 2 → ℕ => e (v 0) (v 1) := by
  induction h with
  | fst => exact .proj 0
  | snd => exact .proj 1
  | const c => exact .const c
  | add _ _ h1 h2 => exact h1.add h2
  | mul _ _ h1 h2 => exact h1.mul h2
  | pow _ _ h1 h2 => exact h1.pow h2

theorem IsExp.toN {f : ℕ → ℕ} (h : IsExp f) : IsExpN fun v : Fin 1 → ℕ => f (v 0) := by
  induction h with
  | id => exact .proj 0
  | const c => exact .const c
  | add _ _ h1 h2 => exact h1.add h2
  | mul _ _ h1 h2 => exact h1.mul h2
  | pow _ _ h1 h2 => exact h1.pow h2

/-- An algebra on the natural numbers from `c` on. Each function maps this domain to itself and is strictly
monotone in each argument. -/
structure NatAlgebra (S : Signature) (c : ℕ) where
  fn : (s : S.Sym) → (Fin (S.arity s) → ℕ) → ℕ
  closed : ∀ s x, (∀ i, c ≤ x i) → c ≤ fn s x
  mono : ∀ s x y (p : Fin (S.arity s)), (∀ i, c ≤ x i) → (∀ i, c ≤ y i) → x p < y p →
    (∀ q, q ≠ p → x q = y q) → fn s x < fn s y

variable {S : Signature} {X Y : Type} {c : ℕ}

/-- The value of a term. -/
def NatAlgebra.eval (I : NatAlgebra S c) (α : X → ℕ) : Term S X → ℕ
  | .var x => α x
  | .app s ts => I.fn s fun p => I.eval α (ts p)

/-- The left side has a larger value than the right side for every assignment in the domain. -/
def NatAlgebra.Orients (I : NatAlgebra S c) (l r : Term S X) : Prop :=
  ∀ α : X → ℕ, (∀ x, c ≤ α x) → I.eval α r < I.eval α l

/-- Addition, multiplication and exponentiation define all functions of the algebra. -/
def NatAlgebra.Exponential (I : NatAlgebra S c) : Prop := ∀ s, IsExpN (I.fn s)

theorem NatAlgebra.eval_ge (I : NatAlgebra S c) {α : X → ℕ} (h : ∀ x, c ≤ α x) (t : Term S X) :
    c ≤ I.eval α t := by
  induction t with
  | var x => exact h x
  | app s ts ih => exact I.closed s _ ih

/-- The instance of a term under a substitution. -/
def Term.subst (σ : X → Term S Y) : Term S X → Term S Y
  | .var x => σ x
  | .app s ts => .app s fun p => (ts p).subst σ

theorem NatAlgebra.eval_subst (I : NatAlgebra S c) (α : Y → ℕ) (σ : X → Term S Y) (t : Term S X) :
    I.eval α (t.subst σ) = I.eval (fun x => I.eval α (σ x)) t := by
  induction t with
  | var x => rfl
  | app s ts ih => exact congrArg (I.fn s) (funext ih)

/-- One rewrite step with the rule `l → r`. -/
inductive RuleStep (l r : Term S X) : Term S Y → Term S Y → Prop
  | root (σ : X → Term S Y) : RuleStep l r (l.subst σ) (r.subst σ)
  | arg (s : S.Sym) (ts : Fin (S.arity s) → Term S Y) (p : Fin (S.arity s)) (t : Term S Y) :
      RuleStep l r (ts p) t → RuleStep l r (.app s ts) (.app s (Function.update ts p t))

theorem NatAlgebra.eval_step (I : NatAlgebra S c) {l r : Term S X} (h : I.Orients l r) {α : Y → ℕ}
    (hα : ∀ x, c ≤ α x) {t t' : Term S Y} (hs : RuleStep l r t t') : I.eval α t' < I.eval α t := by
  induction hs with
  | root σ =>
    rw [I.eval_subst, I.eval_subst]
    exact h _ fun x => I.eval_ge hα _
  | arg s ts p t _ ih =>
    refine I.mono s _ _ p (fun i => I.eval_ge hα _) (fun i => I.eval_ge hα _) ?_ fun q hq => ?_
    · show I.eval α (Function.update ts p t p) < I.eval α (ts p)
      rw [Function.update_self]
      exact ih
    · show I.eval α (Function.update ts p t q) = I.eval α (ts q)
      rw [Function.update_of_ne hq]

/-- A rule that an algebra orients terminates. -/
theorem NatAlgebra.terminates (I : NatAlgebra S c) {l r : Term S X} (h : I.Orients l r) :
    WellFounded fun t' t : Term S Y => RuleStep l r t t' :=
  Subrelation.wf (fun hs => I.eval_step h (α := fun _ => c) (fun _ => le_rfl) hs)
    (InvImage.wf (I.eval fun _ => c) Nat.lt_wfRel.wf)

end Algebras

/-! ## Terms in one variable -/

section OneVariable

/-- The terms in one variable over two constants, two binary symbols and unary symbols with numbers as
names. -/
inductive T1 : Type
  | x
  | o
  | z
  | u (s : ℕ) (t : T1)
  | a (s t : T1)
  | b (s t : T1)

/-- The term with the variable `k`. -/
def T1.toT (k : ℕ) : T1 → Term (sig ℕ) ℕ
  | .x => .var k
  | .o => oT
  | .z => zT
  | .u s t => uT s (t.toT k)
  | .a s t => aT (s.toT k) (t.toT k)
  | .b s t => bT (s.toT k) (t.toT k)

/-- The code of the term with the variable `k`. -/
def T1.cod (k : ℕ) : T1 → List ℕ
  | .x => [2 * k + 5]
  | .o => [0]
  | .z => [1]
  | .u s t => (2 * s + 4) :: t.cod k
  | .a s t => 2 :: (s.cod k ++ t.cod k)
  | .b s t => 3 :: (s.cod k ++ t.cod k)

theorem T1.code_toT (k : ℕ) (t : T1) : code (t.toT k) = t.cod k := by
  induction t with
  | x => rfl
  | o => exact code_oT
  | z => exact code_zT
  | u s t ih =>
    show code (uT s (t.toT k)) = _
    rw [code_uT, ih]
    rfl
  | a s t h1 h2 =>
    show code (aT (s.toT k) (t.toT k)) = _
    rw [code_aT, h1, h2]
    rfl
  | b s t h1 h2 =>
    show code (bT (s.toT k) (t.toT k)) = _
    rw [code_bT, h1, h2]
    rfl

/-- The functions of the symbols. -/
structure Fns where
  o : ℕ
  z : ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  u : ℕ → ℕ → ℕ

/-- The function of a term in one variable. -/
def T1.val (F : Fns) : T1 → ℕ → ℕ
  | .x, v => v
  | .o, _ => F.o
  | .z, _ => F.z
  | .u s t, v => F.u s (t.val F v)
  | .a s t, v => F.a (s.val F v) (t.val F v)
  | .b s t, v => F.b (s.val F v) (t.val F v)

/-- The functions map the domain from `c` on to itself and are strictly monotone in each argument. -/
structure Mono (F : Fns) (c : ℕ) : Prop where
  o : c ≤ F.o
  z : c ≤ F.z
  a : ∀ x y, c ≤ x → c ≤ y → c ≤ F.a x y
  b : ∀ x y, c ≤ x → c ≤ y → c ≤ F.b x y
  u : ∀ s x, c ≤ x → c ≤ F.u s x
  a_left : ∀ x x' y, c ≤ x → c ≤ y → x < x' → F.a x y < F.a x' y
  a_right : ∀ x y y', c ≤ x → c ≤ y → y < y' → F.a x y < F.a x y'
  b_left : ∀ x x' y, c ≤ x → c ≤ y → x < x' → F.b x y < F.b x' y
  b_right : ∀ x y y', c ≤ x → c ≤ y → y < y' → F.b x y < F.b x y'
  u_lt : ∀ s x x', c ≤ x → x < x' → F.u s x < F.u s x'

/-- The functions of the symbols in an algebra. -/
def NatAlgebra.fns {c : ℕ} (I : NatAlgebra (sig ℕ) c) : Fns where
  o := I.fn Op.o fun i => (show Fin 0 from i).elim0
  z := I.fn Op.z fun i => (show Fin 0 from i).elim0
  a x y := I.fn Op.a (show Fin 2 → ℕ from ![x, y])
  b x y := I.fn Op.b (show Fin 2 → ℕ from ![x, y])
  u s x := I.fn (Op.u s) fun _ => x

variable {c : ℕ}

theorem pair_ge {x y : ℕ} (hx : c ≤ x) (hy : c ≤ y) : ∀ i : Fin 2, c ≤ (![x, y] : Fin 2 → ℕ) i :=
  Fin.forall_fin_two.2 ⟨hx, hy⟩

theorem NatAlgebra.mono_fns (I : NatAlgebra (sig ℕ) c) : Mono I.fns c where
  o := I.closed Op.o _ fun i => (show Fin 0 from i).elim0
  z := I.closed Op.z _ fun i => (show Fin 0 from i).elim0
  a x y hx hy := I.closed Op.a (show Fin 2 → ℕ from ![x, y]) (pair_ge hx hy)
  b x y hx hy := I.closed Op.b (show Fin 2 → ℕ from ![x, y]) (pair_ge hx hy)
  u s _ hx := I.closed (Op.u s) _ fun _ => hx
  a_left x x' y hx hy h := I.mono Op.a (show Fin 2 → ℕ from ![x, y]) (show Fin 2 → ℕ from ![x', y])
    (show Fin 2 from 0) (pair_ge hx hy) (pair_ge (hx.trans h.le) hy) h
    (show ∀ q : Fin 2, q ≠ 0 → (![x, y] : Fin 2 → ℕ) q = (![x', y] : Fin 2 → ℕ) q from
      Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => rfl⟩)
  a_right x y y' hx hy h := I.mono Op.a (show Fin 2 → ℕ from ![x, y]) (show Fin 2 → ℕ from ![x, y'])
    (show Fin 2 from 1) (pair_ge hx hy) (pair_ge hx (hy.trans h.le)) h
    (show ∀ q : Fin 2, q ≠ 1 → (![x, y] : Fin 2 → ℕ) q = (![x, y'] : Fin 2 → ℕ) q from
      Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => absurd rfl h⟩)
  b_left x x' y hx hy h := I.mono Op.b (show Fin 2 → ℕ from ![x, y]) (show Fin 2 → ℕ from ![x', y])
    (show Fin 2 from 0) (pair_ge hx hy) (pair_ge (hx.trans h.le) hy) h
    (show ∀ q : Fin 2, q ≠ 0 → (![x, y] : Fin 2 → ℕ) q = (![x', y] : Fin 2 → ℕ) q from
      Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => rfl⟩)
  b_right x y y' hx hy h := I.mono Op.b (show Fin 2 → ℕ from ![x, y]) (show Fin 2 → ℕ from ![x, y'])
    (show Fin 2 from 1) (pair_ge hx hy) (pair_ge hx (hy.trans h.le)) h
    (show ∀ q : Fin 2, q ≠ 1 → (![x, y] : Fin 2 → ℕ) q = (![x, y'] : Fin 2 → ℕ) q from
      Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => absurd rfl h⟩)
  u_lt s x x' hx h := I.mono (Op.u s) (fun _ => x) (fun _ => x') (show Fin 1 from 0) (fun _ => hx)
    (fun _ => hx.trans h.le) h
    (show ∀ q : Fin 1, q ≠ 0 → x = x' from fun q hq => absurd (Subsingleton.elim q 0) hq)

/-- The function of a symbol as a function of the list of its arguments. -/
def Fns.app (F : Fns) : (s : Op ℕ) → (Fin ((sig ℕ).arity s) → ℕ) → ℕ
  | .o, _ => F.o
  | .z, _ => F.z
  | .a, v => F.a (v (0 : Fin 2)) (v (1 : Fin 2))
  | .b, v => F.b (v (0 : Fin 2)) (v (1 : Fin 2))
  | .u s, v => F.u s (v (0 : Fin 1))

/-- The algebra of strictly monotone functions. -/
def Mono.alg {F : Fns} (h : Mono F c) : NatAlgebra (sig ℕ) c where
  fn := F.app
  closed s x hx := by
    cases s with
    | o => exact h.o
    | z => exact h.z
    | a => exact h.a _ _ (hx (0 : Fin 2)) (hx (1 : Fin 2))
    | b => exact h.b _ _ (hx (0 : Fin 2)) (hx (1 : Fin 2))
    | u s => exact h.u s _ (hx (0 : Fin 1))
  mono s x y p hx hy hp hq := by
    cases s with
    | o => exact (show Fin 0 from p).elim0
    | z => exact (show Fin 0 from p).elim0
    | a =>
      have key : ∀ (v w : Fin 2 → ℕ) (p : Fin 2), (∀ i, c ≤ v i) → (∀ i, c ≤ w i) → v p < w p →
          (∀ q, q ≠ p → v q = w q) → F.a (v 0) (v 1) < F.a (w 0) (w 1) := by
        intro v w p hv hw hp hq
        rcases Fin.exists_fin_two.1 ⟨p, rfl⟩ with rfl | rfl
        · rw [← hq 1 (by decide)]
          exact h.a_left _ _ _ (hv 0) (hv 1) hp
        · rw [← hq 0 (by decide)]
          exact h.a_right _ _ _ (hv 0) (hv 1) hp
      exact key x y p hx hy hp hq
    | b =>
      have key : ∀ (v w : Fin 2 → ℕ) (p : Fin 2), (∀ i, c ≤ v i) → (∀ i, c ≤ w i) → v p < w p →
          (∀ q, q ≠ p → v q = w q) → F.b (v 0) (v 1) < F.b (w 0) (w 1) := by
        intro v w p hv hw hp hq
        rcases Fin.exists_fin_two.1 ⟨p, rfl⟩ with rfl | rfl
        · rw [← hq 1 (by decide)]
          exact h.b_left _ _ _ (hv 0) (hv 1) hp
        · rw [← hq 0 (by decide)]
          exact h.b_right _ _ _ (hv 0) (hv 1) hp
      exact key x y p hx hy hp hq
    | u s =>
      have key : ∀ (v w : Fin 1 → ℕ) (p : Fin 1), (∀ i, c ≤ v i) → v p < w p → F.u s (v 0) < F.u s (w 0) := by
        intro v w p hv hp
        rw [Subsingleton.elim p 0] at hp
        exact h.u_lt s _ _ (hv 0) hp
      exact key x y p hx hp

theorem Mono.fns_alg {F : Fns} (h : Mono F c) : h.alg.fns = F := rfl

theorem Mono.alg_exponential {F : Fns} (h : Mono F c) (ha : IsExp2 F.a) (hb : IsExp2 F.b)
    (hu : ∀ s, IsExp (F.u s)) : h.alg.Exponential := by
  intro s
  cases s with
  | o => exact .const _
  | z => exact .const _
  | a => exact ha.toN
  | b => exact hb.toN
  | u s => exact (hu s).toN

theorem NatAlgebra.eval_aT (I : NatAlgebra (sig ℕ) c) (α : ℕ → ℕ) (s t : Term (sig ℕ) ℕ) :
    I.eval α (aT s t) = I.fns.a (I.eval α s) (I.eval α t) :=
  congrArg (I.fn Op.a) (funext (show ∀ p : Fin 2, I.eval α ((![s, t] : Fin 2 → Term (sig ℕ) ℕ) p) =
    (![I.eval α s, I.eval α t] : Fin 2 → ℕ) p from Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

theorem NatAlgebra.eval_bT (I : NatAlgebra (sig ℕ) c) (α : ℕ → ℕ) (s t : Term (sig ℕ) ℕ) :
    I.eval α (bT s t) = I.fns.b (I.eval α s) (I.eval α t) :=
  congrArg (I.fn Op.b) (funext (show ∀ p : Fin 2, I.eval α ((![s, t] : Fin 2 → Term (sig ℕ) ℕ) p) =
    (![I.eval α s, I.eval α t] : Fin 2 → ℕ) p from Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- The value of a term in one variable is the function of the term at the value of the variable. -/
theorem NatAlgebra.eval_toT (I : NatAlgebra (sig ℕ) c) (α : ℕ → ℕ) (k : ℕ) (t : T1) :
    I.eval α (t.toT k) = t.val I.fns (α k) := by
  induction t with
  | x => rfl
  | o => exact congrArg (I.fn Op.o) (funext fun i => (show Fin 0 from i).elim0)
  | z => exact congrArg (I.fn Op.z) (funext fun i => (show Fin 0 from i).elim0)
  | u s t ih => exact congrArg (I.fn (Op.u s)) (funext fun _ => ih)
  | a s t h1 h2 =>
    show I.eval α (aT (s.toT k) (t.toT k)) = _
    rw [I.eval_aT, h1, h2]
    rfl
  | b s t h1 h2 =>
    show I.eval α (bT (s.toT k) (t.toT k)) = _
    rw [I.eval_bT, h1, h2]
    rfl

end OneVariable

/-! ## Lists of terms -/

section Spines

/-- The terms of a list as nested arguments of the symbol `b`. The variables are `k`, `k + 1` and so on. -/
def spine : List T1 → T1 → ℕ → Term (sig ℕ) ℕ
  | [], t, k => t.toT k
  | s :: ss, t, k => bT (s.toT k) (spine ss t (k + 1))

/-- The value of a list of terms. -/
def sval (F : Fns) : List T1 → T1 → (ℕ → ℕ) → ℕ
  | [], t, α => t.val F (α 0)
  | s :: ss, t, α => F.b (s.val F (α 0)) (sval F ss t fun i => α (i + 1))

variable {c : ℕ}

theorem NatAlgebra.eval_spine (I : NatAlgebra (sig ℕ) c) (ss : List T1) (t : T1) :
    ∀ (k : ℕ) (α : ℕ → ℕ), I.eval α (spine ss t k) = sval I.fns ss t fun i => α (k + i) := by
  induction ss with
  | nil => exact fun k α => I.eval_toT α k t
  | cons s ss ih =>
    intro k α
    show I.eval α (bT (s.toT k) (spine ss t (k + 1))) = _
    rw [I.eval_bT, I.eval_toT, ih]
    show I.fns.b _ (sval I.fns ss t fun i => α (k + 1 + i)) =
      I.fns.b _ (sval I.fns ss t fun i => α (k + (i + 1)))
    have h : (fun i => α (k + 1 + i)) = fun i => α (k + (i + 1)) := funext fun i => congrArg α (by omega)
    rw [h]
    rfl

/-- An algebra orients a rule between two lists if and only if the values of the lists decrease. -/
theorem NatAlgebra.orients_spine (I : NatAlgebra (sig ℕ) c) (ls rs : List T1) (l r : T1) :
    I.Orients (spine ls l 0) (spine rs r 0) ↔
      ∀ α : ℕ → ℕ, (∀ i, c ≤ α i) → sval I.fns rs r α < sval I.fns ls l α := by
  have h : ∀ (α : ℕ → ℕ), (fun i => α (0 + i)) = α := fun α => funext fun i => congrArg α (Nat.zero_add i)
  refine forall_congr' fun α => imp_congr Iff.rfl ?_
  rw [I.eval_spine, I.eval_spine, h]

/-- Two functions that come from one argument of a list with fixed values of the other arguments. -/
inductive Ctx (b : ℕ → ℕ → ℕ) (d : ℕ) : (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | here {e e' : ℕ} : d ≤ e → d ≤ e' → Ctx b d (fun x => b x e) fun x => b x e'
  | there {C C' : ℕ → ℕ} {e e' : ℕ} : d ≤ e → d ≤ e' → Ctx b d C C' →
      Ctx b d (fun x => b e (C x)) fun x => b e' (C' x)

/-- The function `g` is at most the function `f` as arguments of the same place of two lists. -/
def PlaceCmp (b : ℕ → ℕ → ℕ) (d : ℕ) (f g : ℕ → ℕ) : Prop :=
  ∃ C C', Ctx b d C C' ∧ ∀ v, d ≤ v → C' (g v) ≤ C (f v)

theorem sval_ge {F : Fns} {d : ℕ} (hb : ∀ x y, d ≤ x → d ≤ y → d ≤ F.b x y) {t : T1}
    (ht : ∀ v, d ≤ v → d ≤ t.val F v) : ∀ {ss : List T1}, (∀ s ∈ ss, ∀ v, d ≤ v → d ≤ s.val F v) →
      ∀ {α : ℕ → ℕ}, (∀ i, d ≤ α i) → d ≤ sval F ss t α
  | [], _, _, hα => ht _ (hα 0)
  | s :: _, h, _, hα => hb _ _ (h s List.mem_cons_self _ (hα 0))
      (sval_ge hb ht (fun s hs => h s (List.mem_cons_of_mem _ hs)) fun i => hα (i + 1))

/-- For each pair of arguments at the same place there are two such functions that give the values of
the two lists. -/
theorem ctx_of_mem {F : Fns} {d : ℕ} (hb : ∀ x y, d ≤ x → d ≤ y → d ≤ F.b x y) {q : T1 × T1}
    (hq : ∀ v, d ≤ v → d ≤ q.1.val F v ∧ d ≤ q.2.val F v) : ∀ {ps : List (T1 × T1)},
      (∀ p ∈ ps, ∀ v, d ≤ v → d ≤ p.1.val F v ∧ d ≤ p.2.val F v) → ∀ p ∈ ps,
        ∃ C C', Ctx F.b d C C' ∧ ∀ v, d ≤ v → ∃ α : ℕ → ℕ, (∀ i, d ≤ α i) ∧
          sval F (ps.map Prod.fst) q.1 α = C (p.1.val F v) ∧ sval F (ps.map Prod.snd) q.2 α = C' (p.2.val F v)
  | [], _, _, h => absurd h List.not_mem_nil
  | r :: ps, hps, p, h => by
    have hps' : ∀ p ∈ ps, ∀ v, d ≤ v → d ≤ p.1.val F v ∧ d ≤ p.2.val F v := fun p hp =>
      hps p (List.mem_cons_of_mem _ hp)
    rcases List.mem_cons.1 h with rfl | h
    · refine ⟨_, _, .here (e := sval F (ps.map Prod.fst) q.1 fun _ => d)
        (e' := sval F (ps.map Prod.snd) q.2 fun _ => d) (sval_ge hb (fun v hv => (hq v hv).1) ?_ fun _ => le_rfl)
        (sval_ge hb (fun v hv => (hq v hv).2) ?_ fun _ => le_rfl), fun v hv =>
          ⟨fun i => Nat.casesOn i v fun _ => d, fun i => ?_, rfl, rfl⟩⟩
      · intro s hs
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
        exact fun v hv => (hps' p hp v hv).1
      · intro s hs
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
        exact fun v hv => (hps' p hp v hv).2
      · cases i with
        | zero => exact hv
        | succ i => exact le_rfl
    · obtain ⟨C, C', hC, h1⟩ := ctx_of_mem hb hq hps' p h
      have h2 := hps r List.mem_cons_self d le_rfl
      refine ⟨_, _, .there (e := r.1.val F d) (e' := r.2.val F d) h2.1 h2.2 hC, fun v hv => ?_⟩
      obtain ⟨α, h3, h4, h5⟩ := h1 v hv
      refine ⟨fun i => Nat.casesOn i d α, fun i => ?_, ?_, ?_⟩
      · cases i with
        | zero => exact le_rfl
        | succ i => exact h3 i
      · show F.b (r.1.val F d) (sval F (ps.map Prod.fst) q.1 α) = F.b (r.1.val F d) (C (p.1.val F v))
        rw [h4]
      · show F.b (r.2.val F d) (sval F (ps.map Prod.snd) q.2 α) = F.b (r.2.val F d) (C' (p.2.val F v))
        rw [h5]

/-- If the value of the second list is at most the value of the first list, then each
argument compares with the argument at the same place. -/
theorem cmp_of_mem {F : Fns} {d : ℕ} (hb : ∀ x y, d ≤ x → d ≤ y → d ≤ F.b x y) {q : T1 × T1}
    (hq : ∀ v, d ≤ v → d ≤ q.1.val F v ∧ d ≤ q.2.val F v) {ps : List (T1 × T1)}
    (hps : ∀ p ∈ ps, ∀ v, d ≤ v → d ≤ p.1.val F v ∧ d ≤ p.2.val F v)
    (h : ∀ α : ℕ → ℕ, (∀ i, d ≤ α i) → sval F (ps.map Prod.snd) q.2 α ≤ sval F (ps.map Prod.fst) q.1 α)
    {p : T1 × T1} (hp : p ∈ ps) : PlaceCmp F.b d (p.1.val F) (p.2.val F) := by
  obtain ⟨C, C', hC, h1⟩ := ctx_of_mem hb hq hps p hp
  refine ⟨C, C', hC, fun v hv => ?_⟩
  obtain ⟨α, h2, h3, h4⟩ := h1 v hv
  rw [← h3, ← h4]
  exact h α h2

/-- The code of a list of terms. -/
theorem code_spine (s : T1) (ss : List T1) (t : T1) (k : ℕ) :
    code (spine (s :: ss) t k) = 3 :: (s.cod k ++ code (spine ss t (k + 1))) := by
  show code (bT (s.toT k) (spine ss t (k + 1))) = _
  rw [code_bT, s.code_toT]

/-- If the codes of the terms depend on the input in a primitive recursive way, so does the code of
the list. -/
theorem spine_primrec {β : Type} [Primcodable β] {g : β → T1} (hg : ∀ k, Primrec fun i => (g i).cod k) :
    ∀ (fs : List (β → T1)), (∀ f ∈ fs, ∀ k, Primrec fun i => (f i).cod k) →
      ∀ k, Primrec fun i => code (spine (fs.map fun f => f i) (g i) k)
  | [], _, k => (hg k).of_eq fun i => ((g i).code_toT k).symm
  | f :: fs, h, k =>
    (Primrec.list_cons.comp (Primrec.const 3) (Primrec.list_append.comp (h f List.mem_cons_self k)
      (spine_primrec hg fs (fun f hf => h f (List.mem_cons_of_mem _ hf)) (k + 1)))).of_eq fun i =>
        (code_spine (f i) (fs.map fun f => f i) (g i) k).symm

end Spines

end ObservationBoundary.Meta.MatrixTermination
