/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.PolynomiallyOriented
import Mathlib.Computability.Reduce

set_option autoImplicit false

/-!
# The many-one reduction to the orientation of one rule in a fixed dimension

Terms over two constants, two binary symbols and unary symbols with natural numbers as names have an
injective prefix code. The maps from two polynomials to the codes of the rules of `FixedDimension.lean`
and `PolynomiallyOriented.lean` are primitive recursive. So the solvability of `P = Q` with every unknown
at least one is many-one reducible to the orientation of one rule by a monotone matrix interpretation of
dimension `D`, for every `D` and every nonempty set of strict coordinates. Over the natural numbers
Matiyasevich's theorem says that the first problem has no algorithm, so the second problem has none. This
holds even for rules that a quadratic interpretation over the natural numbers orients.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Encodable

/-! ## Codes of terms -/

/-- The code of a symbol: `o`, `z`, `a`, `b` are `0`, `1`, `2`, `3`, and the unary symbol `s` is
`2 s + 4`. -/
def tok : Op ℕ → ℕ
  | .o => 0
  | .z => 1
  | .a => 2
  | .b => 3
  | .u s => 2 * s + 4

theorem tok_injective : Function.Injective tok := by
  intro s t h
  cases s <;> cases t <;> simp only [tok] at h <;> first | rfl | omega | skip
  rename_i s t
  have h1 : s = t := by omega
  rw [h1]

theorem tok_ne (s : Op ℕ) (x : ℕ) : tok s ≠ 2 * x + 5 := by
  cases s <;> simp only [tok] <;> omega

/-- The prefix code of a term. The variable `x` is `2 x + 5`. -/
def code : Term (sig ℕ) ℕ → List ℕ
  | .var x => [2 * x + 5]
  | .app s ts => tok s :: (List.ofFn fun p => code (ts p)).flatten

theorem codes_append_inj {n : ℕ} : ∀ (f g : Fin n → Term (sig ℕ) ℕ),
    (∀ i (t' : Term (sig ℕ) ℕ) (u u' : List ℕ), code (f i) ++ u = code t' ++ u' →
      f i = t' ∧ u = u') →
    ∀ u u' : List ℕ, (List.ofFn fun i => code (f i)).flatten ++ u =
      (List.ofFn fun i => code (g i)).flatten ++ u' → f = g ∧ u = u' := by
  induction n with
  | zero =>
    intro f g _ u u' h
    exact ⟨funext fun i => i.elim0, by simpa using h⟩
  | succ n ih =>
    intro f g hf u u' h
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons, List.append_assoc,
      List.append_assoc] at h
    obtain ⟨h1, h2⟩ := hf 0 _ _ _ h
    obtain ⟨h3, h4⟩ := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hf i.succ) u u' h2
    exact ⟨funext fun i => Fin.cases h1 (fun i => congrFun h3 i) i, h4⟩

/-- A code is followed by any list in one way only. -/
theorem code_append_inj (t : Term (sig ℕ) ℕ) : ∀ (t' : Term (sig ℕ) ℕ) (u u' : List ℕ),
    code t ++ u = code t' ++ u' → t = t' ∧ u = u' := by
  induction t with
  | var x =>
    intro t' u u' h
    cases t' with
    | var y =>
      have h1 : (2 * x + 5) :: u = (2 * y + 5) :: u' := h
      obtain ⟨h2, h3⟩ := List.cons.inj h1
      have h4 : x = y := by omega
      exact ⟨by rw [h4], h3⟩
    | app s ts =>
      have h1 : (2 * x + 5) :: u = tok s :: ((List.ofFn fun p => code (ts p)).flatten ++ u') := h
      exact absurd (List.cons.inj h1).1.symm (tok_ne s x)
  | app s ts ih =>
    intro t' u u' h
    cases t' with
    | var y =>
      have h1 : tok s :: ((List.ofFn fun p => code (ts p)).flatten ++ u) = (2 * y + 5) :: u' := h
      exact absurd (List.cons.inj h1).1 (tok_ne s y)
    | app s' ts' =>
      have h1 : tok s :: ((List.ofFn fun p => code (ts p)).flatten ++ u) =
        tok s' :: ((List.ofFn fun p => code (ts' p)).flatten ++ u') := h
      obtain ⟨h2, h3⟩ := List.cons.inj h1
      have h4 : s = s' := tok_injective h2
      subst h4
      obtain ⟨h5, h6⟩ := codes_append_inj ts ts' ih u u' h3
      exact ⟨by rw [h5], h6⟩

/-- The code of a term is injective. -/
theorem code_injective : Function.Injective code := fun t t' h =>
  (code_append_inj t t' [] [] (by rw [h])).1

theorem code_aT (s t : Term (sig ℕ) ℕ) : code (aT s t) = 2 :: (code s ++ code t) := by
  show 2 :: (List.ofFn fun p : Fin 2 => code ((![s, t] : Fin 2 → Term (sig ℕ) ℕ) p)).flatten = _
  simp [List.ofFn_succ]

theorem code_bT (s t : Term (sig ℕ) ℕ) : code (bT s t) = 3 :: (code s ++ code t) := by
  show 3 :: (List.ofFn fun p : Fin 2 => code ((![s, t] : Fin 2 → Term (sig ℕ) ℕ) p)).flatten = _
  simp [List.ofFn_succ]

theorem code_uT (s : ℕ) (t : Term (sig ℕ) ℕ) : code (uT s t) = (2 * s + 4) :: code t := by
  show (2 * s + 4) :: (List.ofFn fun _ : Fin 1 => code t).flatten = _
  simp [List.ofFn_succ]

theorem code_oT : code oT = [0] := by
  show 0 :: (List.ofFn fun p : Fin 0 => _).flatten = _
  simp

theorem code_zT : code zT = [1] := by
  show 1 :: (List.ofFn fun p : Fin 0 => _).flatten = _
  simp

/-! ## The codes of the rules -/

/-- The code of one entry of a list: the symbol `a`, a word, and a variable. -/
def entry (w : List ℕ) (x : ℕ) : List ℕ := 2 :: (w.map (fun s => 2 * s + 4) ++ [2 * x + 5])

theorem code_wordT (w : List ℕ) (x : ℕ) :
    code (wordT w x) = w.map (fun s => 2 * s + 4) ++ [2 * x + 5] := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    show code (uT s (wordT w x)) = _
    rw [code_uT, ih]
    rfl

theorem code_listT (ts : List (Term (sig ℕ) ℕ)) :
    code (listT ts) = (ts.flatMap fun t => 2 :: code t) ++ [1] := by
  induction ts with
  | nil => exact code_zT
  | cons t ts ih =>
    show code (aT t (listT ts)) = _
    rw [code_aT, ih, List.flatMap_cons, List.cons_append, List.cons_append, List.append_assoc]

theorem code_words (ws : List (List ℕ)) (x : ℕ) :
    ((ws.map fun w => wordT w x).flatMap fun t => 2 :: code t) = ws.flatMap fun w => entry w x := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih, code_wordT]
    rfl

/-- The code of the entries of one equation in front of a list. -/
def stepC (n : ℕ) (e : Equation ℕ) (IH : List ℕ) : List ℕ :=
  (e.1.flatMap fun w => entry w n) ++ ((e.2.flatMap fun w => entry w (n + 1)) ++ IH)

/-- The code of the entries of the left side. -/
def codeL (c : ℕ) : List (Equation ℕ) → List ℕ
  | [] => []
  | e :: es => stepC (2 * es.length + c) e (codeL c es)

/-- The code of the entries of the right side. -/
def codeR (c : ℕ) : List (Equation ℕ) → List ℕ
  | [] => []
  | e :: es => stepC (2 * es.length + c) (e.2, e.1) (codeR c es)

theorem codeL_eq (c : ℕ) (es : List (Equation ℕ)) :
    ((itemsL c es).flatMap fun t => 2 :: code t) = codeL c es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [itemsL, List.flatMap_append, List.flatMap_append, code_words, code_words, ih, codeL, stepC,
      List.append_assoc]

theorem codeR_eq (c : ℕ) (es : List (Equation ℕ)) :
    ((itemsR c es).flatMap fun t => 2 :: code t) = codeR c es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [itemsR, List.flatMap_append, List.flatMap_append, code_words, code_words, ih, codeR, stepC,
      List.append_assoc]

theorem code_ruleL (es : List (Equation ℕ)) :
    code (ruleL es) = [2, 5, 2, 7, 2, 0] ++ (codeL 2 es ++ [1]) := by
  rw [ruleL, code_listT, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, codeL_eq, code_oT]
  rfl

theorem code_ruleR (es : List (Equation ℕ)) :
    code (ruleR es) = [2, 7, 2, 5, 2, 1] ++ (codeR 2 es ++ [1]) := by
  rw [ruleR, code_listT, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, codeR_eq, code_zT]
  rfl

theorem code_quadL (D : ℕ) (es : List (Equation ℕ)) :
    code (quadL D es) = (3 :: 0 :: (varsT 0 (D + 1)).flatMap fun t => 2 :: code t) ++
      (codeL (D + 1) es ++ [1]) := by
  rw [quadL, code_bT, code_oT, code_listT, List.flatMap_append, codeL_eq, List.append_assoc]
  rfl

theorem code_quadR (D : ℕ) (es : List (Equation ℕ)) :
    code (quadR D es) = (3 :: 1 :: ((varsT 1 D).flatMap fun t => 2 :: code t) ++ [2, 5]) ++
      (codeR (D + 1) es ++ [1]) := by
  rw [quadR, code_bT, code_zT, code_listT, List.flatMap_append, List.flatMap_cons, codeR_eq]
  simp [code]

/-! ## The maps are primitive recursive -/

theorem entry_primrec : Primrec₂ entry := by
  have h1 : Primrec₂ fun (_ : List ℕ × ℕ) (s : ℕ) => 2 * s + 4 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
      (Primrec.const 4)).to₂
  have h2 : Primrec fun p : List ℕ × ℕ => p.1.map fun s => 2 * s + 4 :=
    Primrec.list_map Primrec.fst h1
  have h3 : Primrec fun p : List ℕ × ℕ => [2 * p.2 + 5] :=
    Primrec.list_cons.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 5)) (Primrec.const [])
  exact (Primrec.list_cons.comp (Primrec.const 2) (Primrec.list_append.comp h2 h3)).to₂

theorem words_primrec {α : Type} [Primcodable α] {f : α → List (List ℕ)} {n : α → ℕ}
    (hf : Primrec f) (hn : Primrec n) : Primrec fun a => (f a).flatMap fun w => entry w (n a) :=
  Primrec.list_flatMap hf (entry_primrec.comp Primrec.snd (hn.comp Primrec.fst)).to₂

theorem stepC_primrec :
    Primrec fun q : ℕ × Equation ℕ × List ℕ => stepC q.1 q.2.1 q.2.2 := by
  have he : Primrec fun q : ℕ × Equation ℕ × List ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
  exact Primrec.list_append.comp (words_primrec (Primrec.fst.comp he) Primrec.fst)
    (Primrec.list_append.comp (words_primrec (Primrec.snd.comp he)
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))) (Primrec.snd.comp Primrec.snd))

theorem index_primrec (c : ℕ) : Primrec
    fun q : List (Equation ℕ) × Equation ℕ × List (Equation ℕ) × List ℕ =>
      2 * q.2.2.1.length + c :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))) (Primrec.const c)

theorem codeL_primrec (c : ℕ) : Primrec (codeL c) := by
  have hh : Primrec₂ fun (_ : List (Equation ℕ)) (q : Equation ℕ × List (Equation ℕ) × List ℕ) =>
      stepC (2 * q.2.1.length + c) q.1 q.2.2 :=
    (stepC_primrec.comp (Primrec.pair (index_primrec c)
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂
  refine (Primrec.list_rec Primrec.id (Primrec.const []) hh).of_eq fun es => ?_
  induction es with
  | nil => rfl
  | cons e es ih =>
    show stepC (2 * es.length + c) e _ = _
    exact congrArg (stepC (2 * es.length + c) e) ih

theorem codeR_primrec (c : ℕ) : Primrec (codeR c) := by
  have hh : Primrec₂ fun (_ : List (Equation ℕ)) (q : Equation ℕ × List (Equation ℕ) × List ℕ) =>
      stepC (2 * q.2.1.length + c) (q.1.2, q.1.1) q.2.2 :=
    (stepC_primrec.comp (Primrec.pair (index_primrec c)
      (Primrec.pair (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂
  refine (Primrec.list_rec Primrec.id (Primrec.const []) hh).of_eq fun es => ?_
  induction es with
  | nil => rfl
  | cons e es ih =>
    show stepC (2 * es.length + c) (e.2, e.1) _ = _
    exact congrArg (stepC (2 * es.length + c) (e.2, e.1)) ih

theorem map_const_primrec {α β σ : Type} [Primcodable α] [Primcodable σ] (L : List β)
    {g : β → α → σ} (h : ∀ b, Primrec (g b)) : Primrec fun a => L.map fun b => g b a := by
  induction L with
  | nil => exact Primrec.const []
  | cons b L ih => exact Primrec.list_cons.comp (h b) ih

theorem flatMap_const_primrec {α β σ : Type} [Primcodable α] [Primcodable σ] (L : List β)
    {g : β → α → List σ} (h : ∀ b, Primrec (g b)) :
    Primrec fun a => L.flatMap fun b => g b a := by
  induction L with
  | nil => exact Primrec.const []
  | cons b L ih =>
    exact (Primrec.list_append.comp (h b) ih).of_eq fun a => by rw [List.flatMap_cons]

/-- The equations of two polynomials with natural numbers as names of the symbols. -/
def eqsN (D : ℕ) (p : List (List ℕ) × List (List ℕ)) : List (Equation ℕ) :=
  (eqs D p.1 p.2).map (mapE encode)

theorem commE_primrec {D : ℕ} (W : Option (Fin D × Fin D)) (b : Fin D × Fin D) :
    Primrec fun k : ℕ => mapE encode (commE W k b : Equation (Nm D ℕ)) := by
  have hk : Primrec fun k : ℕ => (encode (Sum.inr k : Nm D ℕ)) :=
    Primrec.encode.comp Primrec.sumInr
  have h1 : Primrec fun k : ℕ =>
      (ctxW (κ := ℕ) W).map encode ++ [encode (Sum.inr k : Nm D ℕ), encode (Sum.inl b : Nm D ℕ)] :=
    Primrec.list_append.comp (Primrec.const _) (Primrec.list_cons.comp hk (Primrec.const _))
  have h2 : Primrec fun k : ℕ =>
      (ctxW (κ := ℕ) W).map encode ++ [encode (Sum.inl b : Nm D ℕ), encode (Sum.inr k : Nm D ℕ)] :=
    Primrec.list_append.comp (Primrec.const _) (Primrec.list_cons.comp (Primrec.const _)
      (Primrec.list_cons.comp hk (Primrec.const [])))
  refine (Primrec.pair (Primrec.list_cons.comp h1 (Primrec.const []))
    (Primrec.list_cons.comp h2 (Primrec.const []))).of_eq fun k => ?_
  simp [mapE, commE]

theorem eqsN_primrec (D : ℕ) : Primrec (eqsN D) := by
  have hin : Primrec₂ fun (_ : (List (List ℕ) × List (List ℕ)) × List ℕ) (k : ℕ) =>
      encode (Sum.inr k : Nm D ℕ) :=
    ((Primrec.encode.comp Primrec.sumInr).comp Primrec.snd).to₂
  have hw : Primrec₂ fun (_ : List (List ℕ) × List (List ℕ)) (w : List ℕ) =>
      w.map fun k => encode (Sum.inr k : Nm D ℕ) :=
    (Primrec.list_map Primrec.snd hin).to₂
  have h1 : Primrec fun p : List (List ℕ) × List (List ℕ) =>
      ((p.1.map fun w => w.map fun k => encode (Sum.inr k : Nm D ℕ),
        p.2.map fun w => w.map fun k => encode (Sum.inr k : Nm D ℕ)) : Equation ℕ) :=
    Primrec.pair (Primrec.list_map Primrec.fst hw) (Primrec.list_map Primrec.snd hw)
  have h2 : Primrec fun p : List (List ℕ) × List (List ℕ) => (p.1 ++ p.2).flatten :=
    Primrec.list_flatten.comp (Primrec.list_append.comp Primrec.fst Primrec.snd)
  have h3 : Primrec fun k : ℕ => (none :: (pairs D).map some).flatMap fun W =>
      (pairs D).map fun b => mapE encode (commE W k b : Equation (Nm D ℕ)) :=
    flatMap_const_primrec _ fun W => map_const_primrec _ fun b => commE_primrec W b
  have h4 : Primrec fun p : List (List ℕ) × List (List ℕ) =>
      (p.1 ++ p.2).flatten.flatMap fun k => (none :: (pairs D).map some).flatMap fun W =>
        (pairs D).map fun b => mapE encode (commE W k b : Equation (Nm D ℕ)) :=
    Primrec.list_flatMap h2 (h3.comp Primrec.snd).to₂
  refine (Primrec.list_cons.comp h1 (Primrec.list_cons.comp
    (Primrec.const (mapE encode (oneE : Equation (Nm D ℕ))))
    (Primrec.list_append.comp (Primrec.const ((unitEs D ℕ).map (mapE encode))) h4))).of_eq
      fun p => ?_
  unfold eqsN eqs commEs
  rw [List.map_cons, List.map_cons, List.map_append, List.map_flatMap]
  congr 1
  · simp [mapE, polyE, List.map_map, Function.comp_def]
  · congr 2
    refine congrArg (fun g => List.flatMap g _) (funext fun k => ?_)
    rw [List.map_flatMap]
    refine congrArg (fun g => List.flatMap g _) (funext fun W => ?_)
    rw [List.map_map]
    rfl

/-- The code of the one rule of two polynomials. -/
def ruleCode (D : ℕ) (p : List (List ℕ) × List (List ℕ)) : List ℕ × List ℕ :=
  (code (ruleL (eqsN D p)), code (ruleR (eqsN D p)))

/-- The code of the one rule of two polynomials with a quadratic interpretation. -/
def quadCode (D : ℕ) (p : List (List ℕ) × List (List ℕ)) : List ℕ × List ℕ :=
  (code (quadL D (quadEqs D encode p.1 p.2)), code (quadR D (quadEqs D encode p.1 p.2)))

/-- The map from two polynomials to the code of their rule is primitive recursive. -/
theorem ruleCode_primrec (D : ℕ) : Primrec (ruleCode D) := by
  have hL : Primrec fun p : List (List ℕ) × List (List ℕ) =>
      [2, 5, 2, 7, 2, 0] ++ (codeL 2 (eqsN D p) ++ [1]) :=
    Primrec.list_append.comp (Primrec.const _)
      (Primrec.list_append.comp ((codeL_primrec 2).comp (eqsN_primrec D)) (Primrec.const _))
  have hR : Primrec fun p : List (List ℕ) × List (List ℕ) =>
      [2, 7, 2, 5, 2, 1] ++ (codeR 2 (eqsN D p) ++ [1]) :=
    Primrec.list_append.comp (Primrec.const _)
      (Primrec.list_append.comp ((codeR_primrec 2).comp (eqsN_primrec D)) (Primrec.const _))
  exact (Primrec.pair hL hR).of_eq fun p => by rw [ruleCode, code_ruleL, code_ruleR]

/-- Second rule. The map from two polynomials to the code of the rule with a quadratic
interpretation is primitive recursive. -/
theorem quadCode_primrec (D : ℕ) : Primrec (quadCode D) := by
  have h1 : Primrec fun p : List (List ℕ) × List (List ℕ) =>
      (([] :: p.1, [] :: p.2) : List (List ℕ) × List (List ℕ)) :=
    Primrec.pair (Primrec.list_cons.comp (Primrec.const []) Primrec.fst)
      (Primrec.list_cons.comp (Primrec.const []) Primrec.snd)
  have hE : Primrec fun p : List (List ℕ) × List (List ℕ) => quadEqs D encode p.1 p.2 :=
    (eqsN_primrec D).comp h1
  have hL : Primrec fun p : List (List ℕ) × List (List ℕ) =>
      (3 :: 0 :: (varsT 0 (D + 1)).flatMap fun t => 2 :: code t) ++
        (codeL (D + 1) (quadEqs D encode p.1 p.2) ++ [1]) :=
    Primrec.list_append.comp (Primrec.const _)
      (Primrec.list_append.comp ((codeL_primrec (D + 1)).comp hE) (Primrec.const _))
  have hR : Primrec fun p : List (List ℕ) × List (List ℕ) =>
      (3 :: 1 :: ((varsT 1 D).flatMap fun t => 2 :: code t) ++ [2, 5]) ++
        (codeR (D + 1) (quadEqs D encode p.1 p.2) ++ [1]) :=
    Primrec.list_append.comp (Primrec.const _)
      (Primrec.list_append.comp ((codeR_primrec (D + 1)).comp hE) (Primrec.const _))
  exact (Primrec.pair hL hR).of_eq fun p => by rw [quadCode, code_quadL, code_quadR]

/-! ## The decision problems and the reductions -/

section Problems

variable (R : Type*) [CommSemiring R] [LinearOrder R]

/-- Two polynomials `P` and `Q` such that `P = Q` has a solution in `R` with every unknown at least one. A
polynomial is a list of monomials, a monomial a list of unknowns. -/
def SolvablePos (p : List (List ℕ) × List (List ℕ)) : Prop :=
  ∃ m : ℕ → R, (∀ k, 1 ≤ m k) ∧ value m p.1 = value m p.2

/-- Two polynomials `P` and `Q` such that `P = Q` has a solution in `R`. -/
def Solvable (p : List (List ℕ) × List (List ℕ)) : Prop :=
  ∃ m : ℕ → R, value m p.1 = value m p.2

/-- The code of one rewrite rule that a monotone matrix interpretation of dimension `D` over `R`
orients. -/
def MonotoneOrientable (D : ℕ) (J : Set (Fin D)) (δ : R) (c : List ℕ × List ℕ) : Prop :=
  ∃ l r : Term (sig ℕ) ℕ, code l = c.1 ∧ code r = c.2 ∧
    ∃ I : Interpretation R (sig ℕ) D, I.IsMonotone J ∧ I.Orients J δ l r

/-- The code of one rewrite rule that a matrix interpretation of dimension `D` over `R` orients. -/
def Orientable (D : ℕ) (J : Set (Fin D)) (δ : R) (c : List ℕ × List ℕ) : Prop :=
  ∃ l r : Term (sig ℕ) ℕ, code l = c.1 ∧ code r = c.2 ∧
    ∃ I : Interpretation R (sig ℕ) D, I.Orients J δ l r

end Problems

/-- The code of one rewrite rule that a quadratic interpretation over the natural numbers orients. -/
def QuadOrientable (c : List ℕ × List ℕ) : Prop :=
  ∃ l r : Term (sig ℕ) ℕ, code l = c.1 ∧ code r = c.2 ∧
    ∃ k : ℕ, ∀ α : ℕ → ℕ, quad k α r < quad k α l

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [CanonicallyOrderedAdd R] [Archimedean R] {K : Type*} [Field K]

/-- Monotone. For every dimension `D`, every nonempty set of strict coordinates and every positive
step, the solvability of `P = Q` with every unknown at least one is many-one reducible to the orientation
of one rule by a monotone matrix interpretation of dimension `D`. -/
theorem solvablePos_reduces (φ : R →+* K) (hφ : Function.Injective φ) {D : ℕ} {J : Set (Fin D)}
    (hJ : J.Nonempty) {δ : R} (hδ : 0 < δ) : SolvablePos R ≤₀ MonotoneOrientable R D J δ := by
  refine ⟨ruleCode D, (ruleCode_primrec D).to_comp, fun p => ⟨fun h => ?_, ?_⟩⟩
  · exact ⟨_, _, rfl, rfl,
      (one_rule_monotone_iff φ hφ hJ hδ p.1 p.2 (encode_injective (α := Nm D ℕ))).2 h⟩
  · rintro ⟨l, r, hl, hr, h⟩
    have h1 := code_injective hl
    have h2 := code_injective hr
    subst h1 h2
    exact (one_rule_monotone_iff φ hφ hJ hδ p.1 p.2 (encode_injective (α := Nm D ℕ))).1 h

/-- Weakly monotone. The solvability of `P = Q` is many-one reducible to the orientation of one
rule by a matrix interpretation of dimension `D`. -/
theorem solvable_reduces (φ : R →+* K) (hφ : Function.Injective φ) {D : ℕ} {J : Set (Fin D)}
    (hJ : J.Nonempty) {δ : R} (hδ : 0 < δ) : Solvable R ≤₀ Orientable R D J δ := by
  refine ⟨ruleCode D, (ruleCode_primrec D).to_comp, fun p => ⟨fun h => ?_, ?_⟩⟩
  · exact ⟨_, _, rfl, rfl,
      (one_rule_iff φ hφ hJ hδ p.1 p.2 (encode_injective (α := Nm D ℕ))).2 h⟩
  · rintro ⟨l, r, hl, hr, h⟩
    have h1 := code_injective hl
    have h2 := code_injective hr
    subst h1 h2
    exact (one_rule_iff φ hφ hJ hδ p.1 p.2 (encode_injective (α := Nm D ℕ))).1 h

/-- A computable map takes each pair of polynomials to a rule that a quadratic interpretation over
the natural numbers orients, and a monotone matrix interpretation of dimension `D` orients the rule if and
only if `P = Q` has a solution with every unknown at least one. -/
theorem solvablePos_reduces_quad (φ : R →+* K) (hφ : Function.Injective φ) {D : ℕ} {J : Set (Fin D)}
    (hJ : J.Nonempty) (δ : R) : Computable (quadCode D) ∧ (∀ p, QuadOrientable (quadCode D p)) ∧
      ∀ p, SolvablePos R p ↔ MonotoneOrientable R D J δ (quadCode D p) := by
  have key := fun p : List (List ℕ) × List (List ℕ) =>
    quad_rule_iff φ hφ hJ δ p.1 p.2 (encode_injective (α := Nm D ℕ))
  refine ⟨(quadCode_primrec D).to_comp, fun p => ⟨_, _, rfl, rfl, (key p).1⟩, fun p =>
    ⟨fun h => ⟨_, _, rfl, rfl, (key p).2.2 h⟩, ?_⟩⟩
  rintro ⟨l, r, hl, hr, h⟩
  have h1 := code_injective hl
  have h2 := code_injective hr
  subst h1 h2
  exact (key p).2.1 h

/-- **The theorem over the natural numbers.** The hypothesis is Matiyasevich's theorem. Under it, no
algorithm decides for any fixed dimension `D` if a monotone matrix interpretation of dimension `D` over
the natural numbers orients a given rewrite rule. -/
theorem not_computable_monotoneOrientable (matiyasevich : ¬ ComputablePred (SolvablePos ℕ)) {D : ℕ}
    {J : Set (Fin D)} (hJ : J.Nonempty) : ¬ ComputablePred (MonotoneOrientable ℕ D J 1) := fun h =>
  matiyasevich (ComputablePred.computable_of_manyOneReducible
    (solvablePos_reduces (Nat.castRingHom ℚ) Nat.cast_injective hJ one_pos) h)

/-- The weakly monotone form of `not_computable_monotoneOrientable`. -/
theorem not_computable_orientable (matiyasevich : ¬ ComputablePred (Solvable ℕ)) {D : ℕ}
    {J : Set (Fin D)} (hJ : J.Nonempty) : ¬ ComputablePred (Orientable ℕ D J 1) := fun h =>
  matiyasevich (ComputablePred.computable_of_manyOneReducible
    (solvable_reduces (Nat.castRingHom ℚ) Nat.cast_injective hJ one_pos) h)

/-- **The theorem for rules with a quadratic interpretation.** Under Matiyasevich's theorem no computable
function gives the right answer on every rule that a quadratic interpretation over the natural numbers
orients. -/
theorem not_computable_on_quadOrientable (matiyasevich : ¬ ComputablePred (SolvablePos ℕ)) {D : ℕ}
    {J : Set (Fin D)} (hJ : J.Nonempty) :
    ¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧
      ∀ c, QuadOrientable c → (f c = true ↔ MonotoneOrientable ℕ D J 1 c) := by
  rintro ⟨f, hf, h⟩
  obtain ⟨h1, h2, h3⟩ := solvablePos_reduces_quad (Nat.castRingHom ℚ) Nat.cast_injective hJ 1
  refine matiyasevich (ComputablePred.computable_iff.2 ⟨fun p => f (quadCode D p), hf.comp h1, ?_⟩)
  funext p
  exact propext ((h3 p).trans (h _ (h2 p)).symm)

end ObservationBoundary.Meta.MatrixTermination
