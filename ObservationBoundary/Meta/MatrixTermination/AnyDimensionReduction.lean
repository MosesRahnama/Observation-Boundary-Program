/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.AnyDimension
import ObservationBoundary.Meta.MatrixTermination.FixedDimensionReduction

set_option autoImplicit false

/-!
# No algorithm for the orientation of one rule, in a fixed and in some dimension

The maps from two polynomials and from a presentation with a word to the codes of the rules of
`OneRule.lean` are primitive recursive. Matiyasevich's theorem then excludes an algorithm for each fixed
dimension over the natural numbers. Slobodskoi's theorem on finite quotients of groups excludes an
algorithm for the question about some dimension, for every class of matrix interpretations that contains
the monotone ones over the natural numbers and is contained in all interpretations over a coefficient
semiring. A quadratic interpretation over the natural numbers orients every rule in the image of the two
maps, so the images consist of rewrite rules with a known termination proof.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Encodable

/-! ## The codes of the rules -/

theorem code_listB (ts : List (Term (sig ℕ) ℕ)) :
    code (listB ts) = (ts.flatMap fun t => 3 :: code t) ++ [1] := by
  induction ts with
  | nil => exact code_zT
  | cons t ts ih =>
    show code (bT t (listB ts)) = _
    rw [code_bT, ih, List.flatMap_cons, List.cons_append, List.cons_append, List.append_assoc]

/-- The equations with doubled names. -/
def doubleE (E : List (Equation ℕ)) : List (Equation ℕ) := E.map (mapE fun s => 2 * s)

theorem wordF_inner (w : List ℕ) (x : ℕ) :
    wordF (w.map fun s => Frame.u (2 * s)) x = wordT (w.map fun s => 2 * s) x := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    show uT (2 * s) (wordF (w.map fun s => Frame.u (2 * s)) x) = uT (2 * s) _
    rw [ih]

theorem ent_innerL (c : ℕ) (E : List (Equation ℕ)) :
    ent c (innerE E) = itemsL c (doubleE E) := by
  have hw : ∀ (ws : List (List ℕ)) (x : ℕ),
      (ws.map (List.map fun s => Frame.u (2 * s))).map (fun w => wordF w x) =
        (ws.map (List.map fun s => 2 * s)).map fun w => wordT w x := by
    intro ws x
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun w _ => wordF_inner w x
  induction E with
  | nil => rfl
  | cons e E ih =>
    show ((e.1.map (List.map fun s => Frame.u (2 * s))).map _) ++
      ((e.2.map (List.map fun s => Frame.u (2 * s))).map _) ++ ent c (innerE E) =
        ((e.1.map (List.map fun s => 2 * s)).map _) ++ ((e.2.map (List.map fun s => 2 * s)).map _) ++
          itemsL c (doubleE E)
    rw [hw, hw, ih]
    simp only [doubleE, List.length_map]

theorem ent_innerR (c : ℕ) (E : List (Equation ℕ)) :
    ent c ((innerE E).map Prod.swap) = itemsR c (doubleE E) := by
  have hw : ∀ (ws : List (List ℕ)) (x : ℕ),
      (ws.map (List.map fun s => Frame.u (2 * s))).map (fun w => wordF w x) =
        (ws.map (List.map fun s => 2 * s)).map fun w => wordT w x := by
    intro ws x
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun w _ => wordF_inner w x
  induction E with
  | nil => rfl
  | cons e E ih =>
    show ((e.2.map (List.map fun s => Frame.u (2 * s))).map _) ++
      ((e.1.map (List.map fun s => Frame.u (2 * s))).map _) ++ ent c ((innerE E).map Prod.swap) =
        ((e.2.map (List.map fun s => 2 * s)).map _) ++ ((e.1.map (List.map fun s => 2 * s)).map _) ++
          itemsR c (doubleE E)
    rw [hw, hw, ih]
    simp only [doubleE, List.length_map]

/-- The codes of the two entries of the outer equation of the symbol `s` on the left side. -/
def shiftL (s n : ℕ) : List ℕ :=
  [3, 3, 2 * (2 * s) + 4, 2 * n + 5, 1, 3, 2 * (2 * s + 1) + 4, 3, 2 * (n + 1) + 5, 1]

/-- The codes of the two entries of the outer equation of the symbol `s` on the right side. -/
def shiftR (s n : ℕ) : List ℕ :=
  [3, 2 * (2 * s + 1) + 4, 3, 2 * n + 5, 1, 3, 3, 2 * (2 * s) + 4, 2 * (n + 1) + 5, 1]

/-- The code of the outer entries of the left side. -/
def outL : List ℕ → List ℕ
  | [] => (ent 2 frameE).flatMap fun t => 3 :: code t
  | s :: ss => shiftL s (2 * (ss.length + 4) + 2) ++ outL ss

/-- The code of the outer entries of the right side. -/
def outR : List ℕ → List ℕ
  | [] => (ent 2 (frameE.map Prod.swap)).flatMap fun t => 3 :: code t
  | s :: ss => shiftR s (2 * (ss.length + 4) + 2) ++ outR ss

theorem code_shift1 (s x : ℕ) :
    code (wordF [Frame.bl, Frame.u (2 * s)] x) = [3, 2 * (2 * s) + 4, 2 * x + 5, 1] := by
  show code (bT (uT (2 * s) (.var x)) zT) = _
  rw [code_bT, code_uT, code_zT]
  rfl

theorem code_shift2 (s x : ℕ) :
    code (wordF [Frame.u (2 * s + 1), Frame.bl] x) = [2 * (2 * s + 1) + 4, 3, 2 * x + 5, 1] := by
  show code (uT (2 * s + 1) (bT (.var x) zT)) = _
  rw [code_uT, code_bT, code_zT]
  rfl

theorem length_outerE (ss : List ℕ) : (outerE ss).length = ss.length + 4 := by
  rw [outerE, List.length_append, List.length_map]
  rfl

theorem outL_eq (ss : List ℕ) :
    ((ent 2 (outerE ss)).flatMap fun t => 3 :: code t) = outL ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have h1 : ent 2 (outerE (s :: ss)) =
        [wordF [Frame.bl, Frame.u (2 * s)] (2 * (outerE ss).length + 2)] ++
          [wordF [Frame.u (2 * s + 1), Frame.bl] (2 * (outerE ss).length + 2 + 1)] ++
            ent 2 (outerE ss) := rfl
    rw [h1, List.flatMap_append, List.flatMap_append, ih, List.flatMap_singleton,
      List.flatMap_singleton, code_shift1, code_shift2, length_outerE]
    rfl

theorem outR_eq (ss : List ℕ) :
    ((ent 2 ((outerE ss).map Prod.swap)).flatMap fun t => 3 :: code t) = outR ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have h1 : ent 2 ((outerE (s :: ss)).map Prod.swap) =
        [wordF [Frame.u (2 * s + 1), Frame.bl] (2 * ((outerE ss).map Prod.swap).length + 2)] ++
          [wordF [Frame.bl, Frame.u (2 * s)] (2 * ((outerE ss).map Prod.swap).length + 2 + 1)] ++
            ent 2 ((outerE ss).map Prod.swap) := rfl
    rw [h1, List.flatMap_append, List.flatMap_append, ih, List.flatMap_singleton,
      List.flatMap_singleton, code_shift1, code_shift2, List.length_map, length_outerE]
    rfl

theorem code_ruleTL (ss : List ℕ) (E : List (Equation ℕ)) :
    code (ruleTL ss E) = [3, 5, 3, 7, 3, 3, 0] ++
      (codeL (2 * (ss.length + 4) + 2) (doubleE E) ++ ([1] ++ (outL ss ++ [1]))) := by
  rw [ruleTL, tauL, side, code_listB, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
    outL_eq, code_bT, code_oT, code_listT, ent_innerL, codeL_eq, length_outerE]
  simp [code]

theorem code_ruleTR (ss : List ℕ) (E : List (Equation ℕ)) :
    code (ruleTR ss E) = [3, 7, 3, 5, 3, 3, 1] ++
      (codeR (2 * (ss.length + 4) + 2) (doubleE E) ++ ([1] ++ (outR ss ++ [1]))) := by
  rw [ruleTR, tauR, side, code_listB, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
    outR_eq, code_bT, code_zT, code_listT, ent_innerR, codeR_eq, List.length_map, length_outerE]
  simp [code]

/-! ## The maps are primitive recursive -/

theorem index_primrec₂ : Primrec
    fun q : (ℕ × List (Equation ℕ)) × Equation ℕ × List (Equation ℕ) × List ℕ =>
      2 * q.2.2.1.length + q.1.1 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.fst.comp Primrec.fst)

theorem codeL_primrec₂ : Primrec fun q : ℕ × List (Equation ℕ) => codeL q.1 q.2 := by
  have hh : Primrec₂ fun (a : ℕ × List (Equation ℕ))
      (q : Equation ℕ × List (Equation ℕ) × List ℕ) =>
      stepC (2 * q.2.1.length + a.1) q.1 q.2.2 :=
    (stepC_primrec.comp (Primrec.pair index_primrec₂
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂
  refine (Primrec.list_rec Primrec.snd (Primrec.const []) hh).of_eq fun q => ?_
  obtain ⟨c, es⟩ := q
  induction es with
  | nil => rfl
  | cons e es ih =>
    show stepC (2 * es.length + c) e _ = _
    exact congrArg (stepC (2 * es.length + c) e) ih

theorem codeR_primrec₂ : Primrec fun q : ℕ × List (Equation ℕ) => codeR q.1 q.2 := by
  have hh : Primrec₂ fun (a : ℕ × List (Equation ℕ))
      (q : Equation ℕ × List (Equation ℕ) × List ℕ) =>
      stepC (2 * q.2.1.length + a.1) (q.1.2, q.1.1) q.2.2 :=
    (stepC_primrec.comp (Primrec.pair index_primrec₂
      (Primrec.pair (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂
  refine (Primrec.list_rec Primrec.snd (Primrec.const []) hh).of_eq fun q => ?_
  obtain ⟨c, es⟩ := q
  induction es with
  | nil => rfl
  | cons e es ih =>
    show stepC (2 * es.length + c) (e.2, e.1) _ = _
    exact congrArg (stepC (2 * es.length + c) (e.2, e.1)) ih

theorem doubleE_primrec : Primrec doubleE := by
  have h1 : Primrec₂ fun (_ : Equation ℕ × List ℕ) (s : ℕ) => 2 * s :=
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
  have h2 : Primrec₂ fun (_ : Equation ℕ) (w : List ℕ) => w.map fun s => 2 * s :=
    (Primrec.list_map Primrec.snd h1).to₂
  have h3 : Primrec fun e : Equation ℕ => (mapE (fun s => 2 * s) e : Equation ℕ) :=
    Primrec.pair (Primrec.list_map Primrec.fst h2) (Primrec.list_map Primrec.snd h2)
  exact Primrec.list_map Primrec.id (h3.comp Primrec.snd).to₂

theorem linear_primrec {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) (a b : ℕ) :
    Primrec fun x => a * f x + b :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) hf) (Primrec.const b)

theorem shiftL_primrec : Primrec₂ shiftL := by
  have hs : Primrec fun q : ℕ × ℕ => 2 * (2 * q.1) + 4 :=
    linear_primrec (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) 2 4
  have hs' : Primrec fun q : ℕ × ℕ => 2 * (2 * q.1 + 1) + 4 :=
    linear_primrec (linear_primrec Primrec.fst 2 1) 2 4
  have hn : Primrec fun q : ℕ × ℕ => 2 * q.2 + 5 := linear_primrec Primrec.snd 2 5
  have hn' : Primrec fun q : ℕ × ℕ => 2 * (q.2 + 1) + 5 :=
    linear_primrec (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) 2 5
  have k : ∀ m : ℕ, Primrec fun _ : ℕ × ℕ => m := fun m => Primrec.const m
  exact (Primrec.list_cons.comp (k 3) (Primrec.list_cons.comp (k 3) (Primrec.list_cons.comp hs
    (Primrec.list_cons.comp hn (Primrec.list_cons.comp (k 1) (Primrec.list_cons.comp (k 3)
      (Primrec.list_cons.comp hs' (Primrec.list_cons.comp (k 3) (Primrec.list_cons.comp hn'
        (Primrec.const [1])))))))))).to₂

theorem shiftR_primrec : Primrec₂ shiftR := by
  have hs : Primrec fun q : ℕ × ℕ => 2 * (2 * q.1) + 4 :=
    linear_primrec (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) 2 4
  have hs' : Primrec fun q : ℕ × ℕ => 2 * (2 * q.1 + 1) + 4 :=
    linear_primrec (linear_primrec Primrec.fst 2 1) 2 4
  have hn : Primrec fun q : ℕ × ℕ => 2 * q.2 + 5 := linear_primrec Primrec.snd 2 5
  have hn' : Primrec fun q : ℕ × ℕ => 2 * (q.2 + 1) + 5 :=
    linear_primrec (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) 2 5
  have k : ∀ m : ℕ, Primrec fun _ : ℕ × ℕ => m := fun m => Primrec.const m
  exact (Primrec.list_cons.comp (k 3) (Primrec.list_cons.comp hs' (Primrec.list_cons.comp (k 3)
    (Primrec.list_cons.comp hn (Primrec.list_cons.comp (k 1) (Primrec.list_cons.comp (k 3)
      (Primrec.list_cons.comp (k 3) (Primrec.list_cons.comp hs (Primrec.list_cons.comp hn'
        (Primrec.const [1])))))))))).to₂

theorem out_primrec {f : ℕ → ℕ → List ℕ} (hf : Primrec₂ f) (base : List ℕ) {g : List ℕ → List ℕ}
    (h0 : g [] = base) (h1 : ∀ s ss, g (s :: ss) = f s (2 * (ss.length + 4) + 2) ++ g ss) :
    Primrec g := by
  have hi : Primrec fun q : List ℕ × ℕ × List ℕ × List ℕ => 2 * (q.2.2.1.length + 4) + 2 :=
    linear_primrec (Primrec.nat_add.comp (Primrec.list_length.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const 4)) 2 2
  have hh : Primrec₂ fun (_ : List ℕ) (q : ℕ × List ℕ × List ℕ) =>
      f q.1 (2 * (q.2.1.length + 4) + 2) ++ q.2.2 :=
    (Primrec.list_append.comp (hf.comp (Primrec.fst.comp Primrec.snd) hi)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
  refine (Primrec.list_rec Primrec.id (Primrec.const base) hh).of_eq fun ss => ?_
  induction ss with
  | nil => exact h0.symm
  | cons s ss ih =>
    rw [h1]
    exact congrArg (f s (2 * (ss.length + 4) + 2) ++ ·) ih

/-- The code of the rule of a list of closed symbols and a list of equations. -/
def tauCode (q : List ℕ × List (Equation ℕ)) : List ℕ × List ℕ :=
  (code (ruleTL q.1 q.2), code (ruleTR q.1 q.2))

/-- The map from the equations to the code of their rule is primitive recursive. -/
theorem tauCode_primrec : Primrec tauCode := by
  have hc : Primrec fun q : List ℕ × List (Equation ℕ) =>
      ((2 * (q.1.length + 4) + 2, doubleE q.2) : ℕ × List (Equation ℕ)) :=
    Primrec.pair (linear_primrec (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.const 4)) 2 2) (doubleE_primrec.comp Primrec.snd)
  have hoL : Primrec outL := out_primrec shiftL_primrec _ rfl fun _ _ => rfl
  have hoR : Primrec outR := out_primrec shiftR_primrec _ rfl fun _ _ => rfl
  have hL : Primrec fun q : List ℕ × List (Equation ℕ) => [3, 5, 3, 7, 3, 3, 0] ++
      (codeL (2 * (q.1.length + 4) + 2) (doubleE q.2) ++ ([1] ++ (outL q.1 ++ [1]))) :=
    Primrec.list_append.comp (Primrec.const _) (Primrec.list_append.comp (codeL_primrec₂.comp hc)
      (Primrec.list_append.comp (Primrec.const _) (Primrec.list_append.comp (hoL.comp Primrec.fst)
        (Primrec.const _))))
  have hR : Primrec fun q : List ℕ × List (Equation ℕ) => [3, 7, 3, 5, 3, 3, 1] ++
      (codeR (2 * (q.1.length + 4) + 2) (doubleE q.2) ++ ([1] ++ (outR q.1 ++ [1]))) :=
    Primrec.list_append.comp (Primrec.const _) (Primrec.list_append.comp (codeR_primrec₂.comp hc)
      (Primrec.list_append.comp (Primrec.const _) (Primrec.list_append.comp (hoR.comp Primrec.fst)
        (Primrec.const _))))
  exact (Primrec.pair hL hR).of_eq fun q => by rw [tauCode, code_ruleTL, code_ruleTR]

/-- The code of the rule of two polynomials in dimension `D`. -/
def fixedCode (D : ℕ) (p : List (List ℕ) × List (List ℕ)) : List ℕ × List ℕ :=
  tauCode ([], quadEqs D encode p.1 p.2)

/-- Fixed dimension. -/
theorem fixedCode_primrec (D : ℕ) : Primrec (fixedCode D) := by
  have h1 : Primrec fun p : List (List ℕ) × List (List ℕ) =>
      (([] :: p.1, [] :: p.2) : List (List ℕ) × List (List ℕ)) :=
    Primrec.pair (Primrec.list_cons.comp (Primrec.const []) Primrec.fst)
      (Primrec.list_cons.comp (Primrec.const []) Primrec.snd)
  have hE : Primrec fun p : List (List ℕ) × List (List ℕ) => quadEqs D encode p.1 p.2 :=
    (eqsN_primrec D).comp h1
  exact tauCode_primrec.comp (Primrec.pair (Primrec.const []) hE)

theorem expand_primrec : Primrec expand := by
  have hm : Primrec₂ fun (a : (List ℕ × ℕ × List ℕ × List (List ℕ) × List (List ℕ)))
      (v : List ℕ) => a.2.1 :: v :=
    (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂
  have h1 : Primrec fun a : List ℕ × ℕ × List ℕ × List (List ℕ) × List (List ℕ) => a.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h2 : Primrec fun a : List ℕ × ℕ × List ℕ × List (List ℕ) × List (List ℕ) => a.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hh : Primrec₂ fun (_ : List ℕ) (q : ℕ × List ℕ × List (List ℕ) × List (List ℕ)) =>
      ((q.2.2.1.map (q.1 :: ·) ++ q.2.2.2, q.2.2.2.map (q.1 :: ·) ++ q.2.2.1) :
        List (List ℕ) × List (List ℕ)) :=
    (Primrec.pair (Primrec.list_append.comp (Primrec.list_map h1 hm) h2)
      (Primrec.list_append.comp (Primrec.list_map h2 hm) h1)).to₂
  refine (Primrec.list_rec Primrec.id (Primrec.const ([[]], [])) hh).of_eq fun w => ?_
  induction w with
  | nil => rfl
  | cons s w ih =>
    show ((_ : List (List ℕ) × List (List ℕ)).1.map (s :: ·) ++ (_ : List (List ℕ) × List (List ℕ)).2,
      (_ : List (List ℕ) × List (List ℕ)).2.map (s :: ·) ++ (_ : List (List ℕ) × List (List ℕ)).1) = _
    exact congrArg (fun v : List (List ℕ) × List (List ℕ) =>
      (v.1.map (s :: ·) ++ v.2, v.2.map (s :: ·) ++ v.1)) ih

theorem oneW_primrec : Primrec oneW :=
  Primrec.pair (Primrec.fst.comp expand_primrec)
    (Primrec.list_cons.comp (Primrec.const []) (Primrec.snd.comp expand_primrec))

theorem letter_primrec : Primrec letter := by
  have h1 : Primrec fun l : ℕ × Bool => cond l.2 3 4 :=
    Primrec.cond Primrec.snd (Primrec.const 3) (Primrec.const 4)
  refine (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) h1).of_eq
    fun l => ?_
  obtain ⟨i, b⟩ := l
  cases b <;> rfl

theorem letters_primrec : Primrec fun w : List (ℕ × Bool) => w.map letter :=
  Primrec.list_map Primrec.id (letter_primrec.comp Primrec.snd).to₂

theorem gens_primrec : Primrec gens :=
  Primrec.list_map (Primrec.list_append.comp (Primrec.list_flatten.comp Primrec.fst) Primrec.snd)
    (Primrec.fst.comp Primrec.snd).to₂

theorem letterB_primrec (b : Bool) : Primrec fun i : ℕ => letter (i, b) :=
  letter_primrec.comp (Primrec.pair Primrec.id (Primrec.const b))

theorem groupNames_primrec : Primrec groupNames := by
  have h1 : Primrec fun i : ℕ => [letter (i, true), letter (i, false)] :=
    Primrec.list_cons.comp (letterB_primrec true)
      (Primrec.list_cons.comp (letterB_primrec false) (Primrec.const []))
  exact Primrec.list_append.comp (Primrec.const _)
    (Primrec.list_flatMap gens_primrec (h1.comp Primrec.snd).to₂)

theorem groupEqs_primrec : Primrec groupEqs := by
  have hc : ∀ c : ℕ, Primrec fun p : List (List (ℕ × Bool)) × List (ℕ × Bool) =>
      nulW (c :: (p.2.map letter ++ [c])) := fun c =>
    expand_primrec.comp (Primrec.list_cons.comp (Primrec.const c)
      (Primrec.list_append.comp (letters_primrec.comp Primrec.snd) (Primrec.const [c])))
  have h1 : Primrec fun p : List (List (ℕ × Bool)) × List (ℕ × Bool) =>
      colourE :: ([0, 1, 2].map fun c => nulW (c :: (p.2.map letter ++ [c]))) :=
    Primrec.list_cons.comp (Primrec.const _) (map_const_primrec _ hc)
  have h2 : ∀ b : Bool, Primrec fun i : ℕ => oneW [letter (i, b), letter (i, !b)] := fun b =>
    oneW_primrec.comp (Primrec.list_cons.comp (letterB_primrec b)
      (Primrec.list_cons.comp (letterB_primrec (!b)) (Primrec.const [])))
  have h3 : Primrec fun i : ℕ => [oneW [letter (i, true), letter (i, false)],
      oneW [letter (i, false), letter (i, true)]] :=
    Primrec.list_cons.comp (h2 true) (Primrec.list_cons.comp (h2 false) (Primrec.const []))
  have h4 : Primrec fun r : List (ℕ × Bool) => oneW (r.map letter) :=
    oneW_primrec.comp letters_primrec
  exact Primrec.list_append.comp (Primrec.list_append.comp h1
    (Primrec.list_flatMap gens_primrec (h3.comp Primrec.snd).to₂))
      (Primrec.list_map Primrec.fst (h4.comp Primrec.snd).to₂)

/-- The code of the rule of a list of relators and a word. -/
def groupCode (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) : List ℕ × List ℕ :=
  tauCode (groupNames p, groupEqs p)

/-- Some dimension. -/
theorem groupCode_primrec : Primrec groupCode :=
  tauCode_primrec.comp (Primrec.pair groupNames_primrec groupEqs_primrec)

/-! ## Rules with a quadratic interpretation -/

/-- The code of a pair of terms that the quadratic interpretation of `OneRule.lean` orients. -/
def TQuadOrientable (c : List ℕ × List ℕ) : Prop :=
  ∃ l r : Term (sig ℕ) ℕ, code l = c.1 ∧ code r = c.2 ∧
    ∃ k : ℕ, ∀ α : ℕ → ℕ, tquad k α r < tquad k α l

/-- The variable `x` occurs in a term. -/
def Occurs {S : Signature} (x : ℕ) : Term S ℕ → Prop
  | .var y => y = x
  | .app _ ts => ∃ p, Occurs x (ts p)

theorem le_tquadApp {U : Type} (k : ℕ) (s : Op U) (v : Fin ((sig U).arity s) → ℕ)
    (p : Fin ((sig U).arity s)) : v p ≤ tquadApp k s v := by
  cases s with
  | o => exact (show Fin 0 from p).elim0
  | z => exact (show Fin 0 from p).elim0
  | a =>
    have h : ∀ (v : Fin 2 → ℕ) (p : Fin 2), v p ≤ v 0 + v 1 := by
      intro v p
      rcases Fin.exists_fin_two.1 ⟨p, rfl⟩ with rfl | rfl <;> omega
    exact h v p
  | b =>
    have h : ∀ (v : Fin 2 → ℕ) (p : Fin 2), v p ≤ v 0 * v 1 + v 0 + v 1 := by
      intro v p
      rcases Fin.exists_fin_two.1 ⟨p, rfl⟩ with rfl | rfl <;> omega
    exact h v p
  | u s =>
    have h : ∀ (v : Fin 1 → ℕ) (p : Fin 1), v p ≤ v 0 := by
      intro v p
      rw [Subsingleton.elim p 0]
    exact h v p

theorem le_tquad (k : ℕ) (α : ℕ → ℕ) {x : ℕ} {t : Term (sig ℕ) ℕ} (h : Occurs x t) :
    α x ≤ tquad k α t := by
  induction t with
  | var y =>
    have h1 : y = x := h
    rw [h1]
    exact le_rfl
  | app s ts ih =>
    obtain ⟨p, hp⟩ := h
    exact (ih p hp).trans (le_tquadApp k s (fun p => tquad k α (ts p)) p)

theorem tquad_update (k n : ℕ) (α : ℕ → ℕ) {x : ℕ} {t : Term (sig ℕ) ℕ} (h : ¬ Occurs x t) :
    tquad k (Function.update α x n) t = tquad k α t := by
  induction t with
  | var y => exact Function.update_of_ne h _ _
  | app s ts ih =>
    show tquadApp k s _ = tquadApp k s _
    congr 1
    funext p
    exact ih p fun hp => h ⟨p, hp⟩

/-- A pair of terms that the quadratic interpretation orients is a rewrite rule: the left side is
no variable, and every variable of the right side occurs in the left side. -/
theorem isRule_of_tquad {l r : Term (sig ℕ) ℕ} {k : ℕ}
    (h : ∀ α : ℕ → ℕ, tquad k α r < tquad k α l) :
    (∀ x, l ≠ .var x) ∧ ∀ x, Occurs x r → Occurs x l := by
  have hvar : ∀ x, Occurs x r → Occurs x l := by
    intro x hx
    by_contra hl
    have h1 := h (Function.update 0 x (tquad k 0 l))
    rw [tquad_update k _ 0 hl] at h1
    have h2 := le_tquad k (Function.update 0 x (tquad k 0 l)) hx
    rw [Function.update_self] at h2
    omega
  refine ⟨fun x hx => ?_, hvar⟩
  subst hx
  have h1 : tquad k 0 r < 0 := h 0
  omega

/-! ## The decision problems and the theorems -/

section Problems

variable (R : Type*) [CommSemiring R] [LinearOrder R]

/-- The code of one rewrite rule that a matrix interpretation over `R` of some dimension orients, for some
set of strict coordinates and some positive step. -/
def SomeOrientable (c : List ℕ × List ℕ) : Prop :=
  ∃ (D : ℕ) (J : Set (Fin D)) (δ : R), 0 < δ ∧ Orientable R D J δ c

/-- The code of one rewrite rule that a monotone matrix interpretation over `R` of some dimension orients,
with the first coordinate as the strict coordinate, the step one, matrix entries at most two and vector
entries at most one. -/
def SmallOrientable (c : List ℕ × List ℕ) : Prop :=
  ∃ (l r : Term (sig ℕ) ℕ), code l = c.1 ∧ code r = c.2 ∧
    ∃ (D : ℕ) (I : Interpretation R (sig ℕ) (D + 1)), I.IsMonotone {0} ∧
      ((∀ s q i k, I.mat s q i k ≤ 2) ∧ ∀ s i, I.const s i ≤ 1) ∧ I.Orients {0} 1 l r

end Problems

section Theorems

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [CanonicallyOrderedAdd R] [Archimedean R] {K : Type*} [Field K]

/-- The rule of a presentation and a word: the quadratic interpretation orients it, and the two orientation
problems for some dimension have the same answer as the problem of finite quotients. -/
theorem groupCode_iff (φ : R →+* K) (hφ : Function.Injective φ)
    (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) :
    TQuadOrientable (groupCode p) ∧ (SomeOrientable R (groupCode p) ↔ Survives p) ∧
      (SmallOrientable R (groupCode p) ↔ Survives p) := by
  obtain ⟨h1, h2⟩ := some_dimension_iff φ hφ p
  refine ⟨⟨_, _, rfl, rfl, ruleT_quad _ (groupEqs_nonempty p)⟩, ⟨?_, fun hp => ?_⟩,
    ⟨?_, fun hp => ?_⟩⟩
  · rintro ⟨D, J, δ, hδ, l, r, hl, hr, I, h⟩
    have e1 := code_injective hl
    have e2 := code_injective hr
    subst e1 e2
    exact h1.1 ⟨D, J, δ, hδ, I, h⟩
  · obtain ⟨D, J, δ, hδ, I, h⟩ := h1.2 hp
    exact ⟨D, J, δ, hδ, _, _, rfl, rfl, I, h⟩
  · rintro ⟨l, r, hl, hr, h⟩
    have e1 := code_injective hl
    have e2 := code_injective hr
    subst e1 e2
    exact h2.1 h
  · exact ⟨_, _, rfl, rfl, h2.2 hp⟩

/-- The theorem for some dimension. The hypothesis is Slobodskoi's theorem: no algorithm decides
if a word survives in a finite quotient of a finitely presented group. Let `X` be a property of rules that
holds if a monotone matrix interpretation over the natural numbers of some dimension with entries at most
two orients the rule, and that implies an orientation by a matrix interpretation over `R` of some
dimension. No computable function
gives the right answer for `X` on every rule that a quadratic interpretation over the natural numbers
orients. -/
theorem not_computable_some_dimension (φ : R →+* K) (hφ : Function.Injective φ)
    (slobodskoi : ¬ ComputablePred Survives) {X : List ℕ × List ℕ → Prop}
    (h1 : ∀ c, SmallOrientable ℕ c → X c) (h2 : ∀ c, X c → SomeOrientable R c) :
    ¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧
      ∀ c, TQuadOrientable c → (f c = true ↔ X c) := by
  rintro ⟨f, hf, h⟩
  refine slobodskoi (ComputablePred.computable_iff.2
    ⟨fun p => f (groupCode p), hf.comp groupCode_primrec.to_comp, ?_⟩)
  funext p
  obtain ⟨hq, _, hN⟩ := groupCode_iff (Nat.castRingHom ℚ) Nat.cast_injective p
  obtain ⟨_, hR, _⟩ := groupCode_iff φ hφ p
  exact propext ⟨fun hp => (h _ hq).2 (h1 _ (hN.2 hp)), fun hp => hR.1 (h2 _ ((h _ hq).1 hp))⟩

/-- Slobodskoi's theorem for one fixed list of relators gives the hypothesis of
`not_computable_some_dimension`. -/
theorem not_computable_survives {rs : List (List (ℕ × Bool))}
    (h : ¬ ComputablePred fun w : List (ℕ × Bool) => Survives (rs, w)) : ¬ ComputablePred Survives :=
  fun hc => h (ComputablePred.computable_of_manyOneReducible
    ⟨fun w => (rs, w), (Primrec.pair (Primrec.const rs) Primrec.id).to_comp, fun _ => Iff.rfl⟩ hc)

/-- The rule of two polynomials: the quadratic interpretation orients it, and the orientation problems for
the dimension `D` have the same answer as the solvability problems. -/
theorem fixedCode_iff (φ : R →+* K) (hφ : Function.Injective φ) {D : ℕ} {J : Set (Fin D)}
    (hJ : J.Nonempty) {δ : R} (hδ : 0 < δ) (p : List (List ℕ) × List (List ℕ)) :
    TQuadOrientable (fixedCode D p) ∧ (Orientable R D J δ (fixedCode D p) ↔ Solvable R p) ∧
      (MonotoneOrientable R D J δ (fixedCode D p) ↔ SolvablePos R p) := by
  obtain ⟨h1, h2⟩ := tau_fixed_iff φ hφ hJ hδ p.1 p.2 (encode_injective (α := Nm D ℕ))
  have h3 := tau_fixed_monotone_iff φ hφ hJ hδ p.1 p.2 (encode_injective (α := Nm D ℕ))
  refine ⟨⟨_, _, rfl, rfl, h1⟩, ⟨?_, fun hp => ⟨_, _, rfl, rfl, h2.2 hp⟩⟩,
    ⟨?_, fun hp => ⟨_, _, rfl, rfl, h3.2 hp⟩⟩⟩
  · rintro ⟨l, r, hl, hr, h⟩
    have e1 := code_injective hl
    have e2 := code_injective hr
    subst e1 e2
    exact h2.1 h
  · rintro ⟨l, r, hl, hr, h⟩
    have e1 := code_injective hl
    have e2 := code_injective hr
    subst e1 e2
    exact h3.1 h

/-- The theorem for a fixed dimension, monotone. The hypothesis is Matiyasevich's theorem. For
every dimension `D` and every nonempty set of strict coordinates no computable function gives the right
answer on every rule that a quadratic interpretation over the natural numbers orients. -/
theorem not_computable_fixed_monotone (matiyasevich : ¬ ComputablePred (SolvablePos ℕ)) {D : ℕ}
    {J : Set (Fin D)} (hJ : J.Nonempty) :
    ¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧
      ∀ c, TQuadOrientable c → (f c = true ↔ MonotoneOrientable ℕ D J 1 c) := by
  rintro ⟨f, hf, h⟩
  refine matiyasevich (ComputablePred.computable_iff.2
    ⟨fun p => f (fixedCode D p), hf.comp (fixedCode_primrec D).to_comp, ?_⟩)
  funext p
  obtain ⟨h1, _, h3⟩ := fixedCode_iff (Nat.castRingHom ℚ) Nat.cast_injective hJ one_pos p
  exact propext (h3.symm.trans (h _ h1).symm)

/-- The theorem for a fixed dimension, weakly monotone. -/
theorem not_computable_fixed (matiyasevich : ¬ ComputablePred (Solvable ℕ)) {D : ℕ}
    {J : Set (Fin D)} (hJ : J.Nonempty) :
    ¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧
      ∀ c, TQuadOrientable c → (f c = true ↔ Orientable ℕ D J 1 c) := by
  rintro ⟨f, hf, h⟩
  refine matiyasevich (ComputablePred.computable_iff.2
    ⟨fun p => f (fixedCode D p), hf.comp (fixedCode_primrec D).to_comp, ?_⟩)
  funext p
  obtain ⟨h1, h2, _⟩ := fixedCode_iff (Nat.castRingHom ℚ) Nat.cast_injective hJ one_pos p
  exact propext (h2.symm.trans (h _ h1).symm)

end Theorems

end ObservationBoundary.Meta.MatrixTermination
