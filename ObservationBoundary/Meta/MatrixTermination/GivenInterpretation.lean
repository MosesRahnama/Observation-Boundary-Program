/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.CoefficientDomain
import ObservationBoundary.Meta.MatrixTermination.NumberAlgebras

set_option autoImplicit false

/-!
# The test of one given interpretation

One fixed polynomial interpretation on the natural numbers gives a constant the value zero, each unary symbol
the function `x + 1` and two binary symbols the functions `x + y` and `x y + x + y`. Each polynomial with
natural coefficients in the numbers `x + 1` and with constant term one is the value of a term plus one. So the
interpretation orients the rule of two polynomials if and only if the polynomials have different values for all
positive integers. Under Matiyasevich's theorem no algorithm decides if this one interpretation orients a given
term rewrite rule.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

section Given

/-- The functions of the fixed interpretation. -/
def fixF : Fns where
  o := 0
  z := 0
  a x y := x + y
  b x y := x * y + x + y
  u _ x := x + 1

theorem fixF_mono : Mono fixF 0 where
  o := le_rfl
  z := le_rfl
  a _ _ _ _ := Nat.zero_le _
  b _ _ _ _ := Nat.zero_le _
  u _ _ _ := Nat.zero_le _
  a_left _ _ y _ _ h := Nat.add_lt_add_right h y
  a_right x _ _ _ _ h := Nat.add_lt_add_left h x
  b_left x x' y _ _ h := by
    show x * y + x + y < x' * y + x' + y
    have h1 : x * y ≤ x' * y := Nat.mul_le_mul_right _ h.le
    omega
  b_right x y y' _ _ h := by
    show x * y + x + y < x * y' + x + y'
    have h1 : x * y ≤ x * y' := Nat.mul_le_mul_left _ h.le
    omega
  u_lt _ _ _ _ h := Nat.succ_lt_succ h

/-- The fixed interpretation. -/
def fixI : NatAlgebra (sig ℕ) 0 := fixF_mono.alg

/-- A product of variables. -/
def prodT (w : List ℕ) : Term (sig ℕ) ℕ := w.foldr (fun k t => bT (.var k) t) oT

/-- One plus a sum of products. -/
def sumT (P : List (List ℕ)) : Term (sig ℕ) ℕ := P.foldr (fun w t => uT 0 (aT (prodT w) t)) oT

theorem eval_prodT (α : ℕ → ℕ) (w : List ℕ) : fixI.eval α (prodT w) + 1 = (w.map fun k => α k + 1).prod := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    have h1 : fixI.eval α (prodT (k :: w)) = α k * fixI.eval α (prodT w) + α k + fixI.eval α (prodT w) :=
      fixI.eval_bT α (.var k) (prodT w)
    rw [h1, List.map_cons, List.prod_cons, ← ih]
    ring

theorem eval_sumT (α : ℕ → ℕ) (P : List (List ℕ)) :
    fixI.eval α (sumT P) + 1 = value (fun k => α k + 1) P + 1 := by
  induction P with
  | nil => rfl
  | cons w P ih =>
    have h1 : fixI.eval α (sumT (w :: P)) = fixI.eval α (aT (prodT w) (sumT P)) + 1 := rfl
    have h2 : fixI.eval α (aT (prodT w) (sumT P)) = fixI.eval α (prodT w) + fixI.eval α (sumT P) :=
      fixI.eval_aT α (prodT w) (sumT P)
    have h3 := eval_prodT α w
    have h4 : value (fun k => α k + 1) (w :: P) = (w.map fun k => α k + 1).prod + value (fun k => α k + 1) P := by
      simp only [value, List.map_cons, List.sum_cons]
    omega

/-- The two sides of the rule of two polynomials. -/
def givenL (p : List (List ℕ) × List (List ℕ)) : Term (sig ℕ) ℕ := sumT (mulP p.1 p.1 ++ mulP p.2 p.2)
def givenR (p : List (List ℕ) × List (List ℕ)) : Term (sig ℕ) ℕ := sumT (mulP p.1 p.2 ++ mulP p.1 p.2)

theorem square_lt (a b : ℕ) : a * b + a * b < a * a + b * b ↔ a ≠ b := by
  constructor
  · rintro h rfl
    exact absurd h (lt_irrefl _)
  · intro h
    rcases Nat.lt_or_gt_of_ne h with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      nlinarith [Nat.zero_le k]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      nlinarith [Nat.zero_le k]

/-- The fixed interpretation orients the rule of `P` and `Q` if and only if `P = Q` has no solution
in positive integers. -/
theorem fix_orients_iff (p : List (List ℕ) × List (List ℕ)) :
    fixI.Orients (givenL p) (givenR p) ↔ ¬ SolvablePos ℕ p := by
  have key : ∀ α : ℕ → ℕ, fixI.eval α (givenR p) < fixI.eval α (givenL p) ↔
      value (fun k => α k + 1) p.1 ≠ value (fun k => α k + 1) p.2 := fun α => by
    have h1 := eval_sumT α (mulP p.1 p.1 ++ mulP p.2 p.2)
    have h2 := eval_sumT α (mulP p.1 p.2 ++ mulP p.1 p.2)
    rw [value_append, value_mulP, value_mulP] at h1
    rw [value_append, value_mulP] at h2
    rw [← square_lt]
    unfold givenL givenR
    omega
  constructor
  · rintro h ⟨m, hm, he⟩
    refine (key fun k => m k - 1).1 (h _ fun _ => Nat.zero_le _) ?_
    have h1 : (fun k => m k - 1 + 1) = m := funext fun k => Nat.sub_add_cancel (hm k)
    rw [h1]
    exact he
  · exact fun h α _ => (key α).2 fun he => h ⟨fun k => α k + 1, fun k => Nat.succ_pos _, he⟩

/-- The terms over one constant, one unary symbol and the two binary symbols. -/
inductive Four : Term (sig ℕ) ℕ → Prop
  | var (k : ℕ) : Four (.var k)
  | o : Four oT
  | u {t : Term (sig ℕ) ℕ} : Four t → Four (uT 0 t)
  | a {s t : Term (sig ℕ) ℕ} : Four s → Four t → Four (aT s t)
  | b {s t : Term (sig ℕ) ℕ} : Four s → Four t → Four (bT s t)

theorem four_prodT (w : List ℕ) : Four (prodT w) := by
  induction w with
  | nil => exact .o
  | cons k w ih => exact .b (.var k) ih

theorem four_sumT (P : List (List ℕ)) : Four (sumT P) := by
  induction P with
  | nil => exact .o
  | cons w P ih => exact .u (.a (four_prodT w) ih)

/-- The entry of a product of variables in front of a code. -/
def prodC (w : List ℕ) : List ℕ := w.flatMap (fun k => [3, 2 * k + 5]) ++ [0]

theorem code_prodT (w : List ℕ) : code (prodT w) = prodC w := by
  induction w with
  | nil => exact code_oT
  | cons k w ih =>
    show code (bT (.var k) (prodT w)) = _
    rw [code_bT, ih]
    rfl

theorem code_sumT (P : List (List ℕ)) :
    code (sumT P) = (P.flatMap fun w => 4 :: 2 :: prodC w) ++ [0] := by
  induction P with
  | nil => exact code_oT
  | cons w P ih =>
    show code (uT 0 (aT (prodT w) (sumT P))) = _
    rw [code_uT, code_aT, ih, code_prodT, List.flatMap_cons]
    simp only [List.cons_append, List.append_assoc, Nat.mul_zero, Nat.zero_add]

theorem code_sumT_primrec {β : Type} [Primcodable β] {f : β → List (List ℕ)} (hf : Primrec f) :
    Primrec fun i => code (sumT (f i)) := by
  have h1 : Primrec₂ fun (_ : List ℕ) (k : ℕ) => [3, 2 * k + 5] :=
    (Primrec.list_cons.comp (Primrec.const 3) (Primrec.list_cons.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 5)) (Primrec.const []))).to₂
  have h2 : Primrec prodC := Primrec.list_append.comp (Primrec.list_flatMap Primrec.id h1) (Primrec.const [0])
  have h3 : Primrec₂ fun (_ : β) (w : List ℕ) => 4 :: 2 :: prodC w :=
    (Primrec.list_cons.comp (Primrec.const 4) (Primrec.list_cons.comp (Primrec.const 2)
      (h2.comp Primrec.snd))).to₂
  exact (Primrec.list_append.comp (Primrec.list_flatMap hf h3) (Primrec.const [0])).of_eq fun i =>
    (code_sumT (f i)).symm

/-- The code of one rewrite rule that the fixed interpretation orients. -/
def FixOrients (x : List ℕ × List ℕ) : Prop :=
  ∃ l r : Term (sig ℕ) ℕ, code l = x.1 ∧ code r = x.2 ∧ fixI.Orients l r

theorem mulP_flat_primrec : Primrec₂ (mulP (κ := ℕ)) :=
  Primrec.list_flatMap Primrec.fst
    (Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

/-- The hypothesis is Matiyasevich's theorem. Under it, no algorithm decides if the one fixed
polynomial interpretation orients a given term rewrite rule over four symbols: one constant, one unary symbol
and two binary symbols. -/
theorem not_computable_given (matiyasevich : ¬ ComputablePred (SolvablePos ℕ)) {D : List ℕ × List ℕ → Prop}
    (hD : ∀ l r : Term (sig ℕ) ℕ, Four l → Four r → (D (code l, code r) ↔ fixI.Orients l r)) :
    ¬ ComputablePred D := by
  intro h
  have e1 : Primrec fun p : List (List ℕ) × List (List ℕ) => p.1 := Primrec.fst
  have e2 : Primrec fun p : List (List ℕ) × List (List ℕ) => p.2 := Primrec.snd
  have hF : Primrec fun p : List (List ℕ) × List (List ℕ) => (code (givenL p), code (givenR p)) :=
    Primrec.pair
      (code_sumT_primrec (Primrec.list_append.comp (mulP_flat_primrec.comp e1 e1) (mulP_flat_primrec.comp e2 e2)))
      (code_sumT_primrec (Primrec.list_append.comp (mulP_flat_primrec.comp e1 e2) (mulP_flat_primrec.comp e1 e2)))
  have h1 : (fun p => ¬ SolvablePos ℕ p) ≤₀ D :=
    ⟨_, hF.to_comp, fun p => (fix_orients_iff p).symm.trans (hD _ _ (four_sumT _) (four_sumT _)).symm⟩
  have h2 := (ComputablePred.computable_of_manyOneReducible h1 h).not
  exact matiyasevich (h2.of_eq fun p => not_not)

/-- The same statement for rules over all symbols of the signature. -/
theorem not_computable_fixOrients (matiyasevich : ¬ ComputablePred (SolvablePos ℕ)) :
    ¬ ComputablePred FixOrients :=
  not_computable_given matiyasevich fun l r _ _ => by
    constructor
    · rintro ⟨l', r', h1, h2, h3⟩
      have e1 : l' = l := code_injective h1
      have e2 : r' = r := code_injective h2
      subst e1 e2
      exact h3
    · exact fun h => ⟨l, r, rfl, rfl, h⟩

end Given

end ObservationBoundary.Meta.MatrixTermination
