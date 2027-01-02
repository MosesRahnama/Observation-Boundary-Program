/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.QueueMachine
import Mathlib.Data.Set.Finite.Lattice

set_option autoImplicit false

/-!
# One fixed queue machine without a decision procedure

A diagonal argument gives a partial recursive function with the values zero and one that no total computable
function extends. Mathlib compiles the function to a stack machine, and `QueueMachine.lean` simulates the
stack machine by a machine with one queue. The start word of an input is primitive recursive in the input.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Turing Turing.PartrecToTM2

/-! ## A partial function that no computable function extends -/

/-- A program with the values zero and one. No computable function is `false` for all inputs with the value
zero and `true` for all inputs with the value one. -/
theorem exists_inseparable : ∃ c : ToPartrec.Code, ¬ ∃ f : ℕ → Bool, Computable f ∧
    ∀ n, (c.eval [n] = Part.some [0] → f n = false) ∧ (c.eval [n] = Part.some [1] → f n = true) := by
  let g : ℕ →. ℕ := fun n =>
    ((Denumerable.ofNat Nat.Partrec.Code n).eval n).map fun v => if v = 0 then 1 else 0
  have hg : Partrec g := by
    have h1 : Partrec fun n : ℕ => (Denumerable.ofNat Nat.Partrec.Code n).eval n :=
      Nat.Partrec.Code.eval_part.comp (Computable.ofNat Nat.Partrec.Code) Computable.id
    have h2 : Computable₂ fun (_ : ℕ) (v : ℕ) => if v = 0 then 1 else 0 :=
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 1)
        (Primrec.const 0)).to_comp.to₂
    exact h1.map h2
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hg)
  have hc' : ∀ n, c.eval [n] = pure <$> g n := fun n => hc ⟨[n], rfl⟩
  refine ⟨c, ?_⟩
  rintro ⟨f, hf, h⟩
  have h1 : Computable fun n => cond (f n) 1 0 :=
    Computable.cond hf (Computable.const 1) (Computable.const 0)
  obtain ⟨e, he⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 h1.partrec)
  have h2 : g (Encodable.encode e) =
      Part.some (if cond (f (Encodable.encode e)) 1 0 = 0 then 1 else 0) := by
    show ((Denumerable.ofNat Nat.Partrec.Code (Encodable.encode e)).eval (Encodable.encode e)).map _ = _
    rw [Denumerable.ofNat_encode, he]
    exact Part.map_some _ _
  obtain ⟨h3, h4⟩ := h (Encodable.encode e)
  rw [hc', h2] at h3 h4
  cases hfe : f (Encodable.encode e) with
  | false =>
    rw [hfe] at h4
    have h5 := h4 (Part.map_some _ _)
    cases h5
  | true =>
    rw [hfe] at h3
    have h5 := h3 (Part.map_some _ _)
    cases h5

/-! ## The letters of the queue and the start word -/

/-- The names of the letters. -/
def nameL : QLetter K' Γ' → ℕ
  | .mark .main => 0
  | .mark .rev => 1
  | .mark .aux => 2
  | .mark .stack => 3
  | .sym .consₗ => 4
  | .sym .cons => 5
  | .sym .bit0 => 6
  | .sym .bit1 => 7
  | .fin => 8

/-- The letter of a name. -/
def unnameL : ℕ → QLetter K' Γ'
  | 0 => .mark .main
  | 1 => .mark .rev
  | 2 => .mark .aux
  | 3 => .mark .stack
  | 4 => .sym .consₗ
  | 5 => .sym .cons
  | 6 => .sym .bit0
  | 7 => .sym .bit1
  | _ => .fin

theorem unnameL_nameL : Function.LeftInverse unnameL nameL := by
  intro a
  rcases a with k | g | _
  · cases k <;> rfl
  · cases g <;> rfl
  · rfl

instance : Finite (QLetter K' Γ') := by
  refine Finite.of_surjective (fun i : Fin 9 => unnameL i) fun a => ?_
  refine ⟨⟨nameL a, ?_⟩, unnameL_nameL a⟩
  rcases a with k | g | _
  · cases k <;> decide
  · cases g <;> decide
  · decide

/-- The digits of a number as names of letters. -/
def digitsN (n : ℕ) : List ℕ := (trNat n).map fun g => nameL (.sym g)

theorem trNum_bit1 (x : Num) : trNum x.bit1 = Γ'.bit1 :: trNum x := by
  cases x <;> rfl

theorem trNum_bit0 {x : Num} (hx : x ≠ 0) : trNum x.bit0 = Γ'.bit0 :: trNum x := by
  cases x with
  | zero => exact absurd rfl hx
  | pos p => rfl

theorem digitsN_zero : digitsN 0 = [] := by
  rw [digitsN, trNat_zero]
  rfl

theorem digitsN_rec {n : ℕ} (hn : n ≠ 0) :
    digitsN n = (if n % 2 = 1 then 7 else 6) :: digitsN (n / 2) := by
  have h1 : ∀ m : ℕ, ((m + m : ℕ) : Num) = (m : Num).bit0 := fun m => by
    rw [Nat.cast_add, Num.bit0_of_bit0]
  have h2 : ∀ m : ℕ, ((m + m + 1 : ℕ) : Num) = (m : Num).bit1 := fun m => by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Num.bit1_of_bit1]
  by_cases h : n % 2 = 1
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + m + 1 := ⟨n / 2, by omega⟩
    rw [if_pos h, show (m + m + 1) / 2 = m by omega, digitsN, trNat, h2, trNum_bit1]
    rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + m := ⟨n / 2, by omega⟩
    have hm : (m : Num) ≠ 0 := by
      intro h3
      have h4 : ((m : Num) : ℕ) = ((0 : Num) : ℕ) := congrArg _ h3
      rw [Num.to_of_nat] at h4
      have h5 : m = 0 := h4
      omega
    rw [if_neg h, show (m + m) / 2 = m by omega, digitsN, trNat, h1, trNum_bit0 hm]
    rfl

theorem digitsN_primrec : Primrec digitsN := by
  have hg : Primrec₂ fun (_ : Unit) (l : List (List ℕ)) =>
      some (if l.length = 0 then ([] : List ℕ) else
        (if l.length % 2 = 1 then 7 else 6) :: l.getD (l.length / 2) []) := by
    have hl : Primrec fun q : Unit × List (List ℕ) => q.2.length := Primrec.list_length.comp Primrec.snd
    have h1 : Primrec fun q : Unit × List (List ℕ) => if q.2.length % 2 = 1 then 7 else 6 :=
      Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hl (Primrec.const 2)) (Primrec.const 1))
        (Primrec.const 7) (Primrec.const 6)
    have h2 : Primrec fun q : Unit × List (List ℕ) => q.2.getD (q.2.length / 2) [] :=
      (Primrec.list_getD []).comp Primrec.snd (Primrec.nat_div.comp hl (Primrec.const 2))
    exact (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp hl (Primrec.const 0))
      (Primrec.const []) (Primrec.list_cons.comp h1 h2))).to₂
  have h := Primrec.nat_strong_rec (fun (_ : Unit) n => digitsN n) hg fun a n => by
    rw [List.length_map, List.length_range]
    show _ = some (digitsN n)
    by_cases hn : n = 0
    · rw [if_pos hn, hn, digitsN_zero]
    · rw [if_neg hn, digitsN_rec hn]
      congr 2
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      rfl
  exact h.comp (Primrec.const ()) Primrec.id

/-- The stacks in the order of the queue. -/
def stackList : List K' := [.main, .rev, .aux, .stack]

/-- The start word of an input. -/
def startW (n : ℕ) : List (QLetter K' Γ') := encS stackList (K'.elim (trList [n]) [] [] [])

theorem startW_names (n : ℕ) : (startW n).map nameL = 0 :: (digitsN n ++ [5, 1, 2, 3, 8]) := by
  have h1 : startW n = QLetter.mark K'.main :: ((trList [n]).map QLetter.sym ++
      [QLetter.mark K'.rev, QLetter.mark K'.aux, QLetter.mark K'.stack, QLetter.fin]) := by
    simp [startW, encS, body, stackList, K'.elim]
  rw [h1, show trList [n] = trNat n ++ [Γ'.cons] from rfl, digitsN]
  simp [nameL, Function.comp_def]

theorem startW_primrec : Primrec fun n => (startW n).map nameL :=
  (Primrec.list_cons.comp (Primrec.const 0)
    (Primrec.list_append.comp digitsN_primrec (Primrec.const [5, 1, 2, 3, 8]))).of_eq fun n =>
      (startW_names n).symm

/-! ## The fixed machine -/

/-- The letter `1` on top of the output leads to the second final state. -/
def isOne : Γ' → Bool
  | .bit1 => true
  | _ => false

/-- One queue machine with finitely many states and letters, a start state and two final states has
the following properties. The start words are primitive recursive in the input. The queue is never empty. No
computable function is `false` on the inputs that lead to the first final state and `true` on the inputs that
lead to the second one. -/
theorem exists_queue_machine : ∃ (Q A : Type) (_ : Finite Q) (_ : Finite A) (M : QueueMachine Q A)
    (q₀ z₀ z₁ : Q) (nm : A → ℕ) (w : ℕ → List A),
    z₀ ≠ z₁ ∧ (∀ a, M.next z₀ a = z₀) ∧ (∀ a, M.next z₁ a = z₁) ∧ Function.Injective nm ∧
      (Primrec fun n => (w n).map nm) ∧ (∀ n i, (M.run (q₀, w n) i).2 ≠ []) ∧
        ¬ ∃ f : ℕ → Bool, Computable f ∧ ∀ n,
          (M.Reaches (q₀, w n) z₀ → f n = false) ∧ (M.Reaches (q₀, w n) z₁ → f n = true) := by
  obtain ⟨c, hc⟩ := exists_inseparable
  let l₀ : Λ' := trNormal c Cont'.halt
  let j₀ : Option Γ' → Λ' := fun _ => l₀
  have hY : @TM2.Supports _ _ _ _ ⟨l₀⟩ tr (codeSupp c Cont'.halt) := tr_supports c Cont'.halt
  let T : Set (StackStmt K' Γ' Λ' (Option Γ')) :=
    {q | ∃ l ∈ codeSupp c Cont'.halt, q ∈ TM2.stmts₁ (tr l)} ∪ {TM2.Stmt.goto j₀}
  have hT : Closed tr T := @closed_of_supports K' Γ' Λ' (Option Γ') tr ⟨l₀⟩ _ hY j₀ fun _ => hY.1
  have hTf : T.Finite := by
    refine Set.Finite.union ?_ (Set.finite_singleton _)
    have h1 : (⋃ l ∈ (codeSupp c Cont'.halt : Set Λ'),
        (TM2.stmts₁ (tr l) : Set (StackStmt K' Γ' Λ' (Option Γ')))).Finite :=
      (codeSupp c Cont'.halt).finite_toSet.biUnion fun l _ => (TM2.stmts₁ (tr l)).finite_toSet
    refine h1.subset fun q hq => ?_
    obtain ⟨l, hl, hq⟩ := hq
    exact Set.mem_biUnion hl hq
  let M₀ : QueueMachine (Ctrl K' Γ' Λ' (Option Γ')) (QLetter K' Γ') := queueOf tr .main isOne
  have hP : ∀ s ∈ InSet T, ∀ a, M₀.next s a ∈ InSet T := next_mem tr .main isOne hT
  have hfin : Finite (InSet T) := (inSet_finite hTf).to_subtype
  let q₀ : InSet T := ⟨.inl (TM2.Stmt.goto j₀, none, .seek), Or.inr rfl⟩
  let z : Bool → InSet T := fun b => ⟨.inr b, trivial⟩
  have hnodup : stackList.Nodup := by decide
  have hall : ∀ k, k ∈ stackList := fun k => by cases k <;> decide
  have hrun : ∀ n i, ((((M₀.restrict (InSet T) hP).run (q₀, startW n) i).1.1,
      ((M₀.restrict (InSet T) hP).run (q₀, startW n) i).2)) = M₀.run (q₀.1, startW n) i := fun n i =>
    QueueMachine.restrict_run (InSet T) hP (q₀, startW n) i
  have hreach : ∀ (n : ℕ) (x : ℕ), c.eval [n] = Part.some [x] → ∀ g gs, trList [x] = g :: gs →
      (M₀.restrict (InSet T) hP).Reaches (q₀, startW n) (z (isOne g)) := by
    intro n x hx g gs hg
    have h1 : halt [x] ∈ Turing.eval (TM2.step tr) (init c [n]) := by
      rw [PartrecToTM2.tr_eval, hx]
      exact Part.mem_map _ (Part.mem_some _)
    have h2 : StackRep stackList (init c [n]) (q₀.1, startW n) := ⟨j₀, rfl, rfl⟩
    obtain ⟨i, hi⟩ := reaches_of_eval tr .main isOne hnodup hall h2 h1 (g := g) (gs := gs) hg
    refine ⟨i, Subtype.ext ?_⟩
    exact (congrArg Prod.fst (hrun n i)).trans hi
  refine ⟨InSet T, QLetter K' Γ', hfin, inferInstance, M₀.restrict (InSet T) hP, q₀, z false, z true, nameL,
    startW, ?_, fun a => rfl, fun a => rfl, unnameL_nameL.injective, startW_primrec, fun n i h => ?_, ?_⟩
  · intro h
    have h1 : (Sum.inr false : Ctrl K' Γ' Λ' (Option Γ')) = Sum.inr true := congrArg Subtype.val h
    cases h1
  · have h1 : QLetter.fin ∈ (M₀.run (q₀.1, startW n) i).2 := by
      refine fin_mem_run tr .main isOne ?_ i
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)
    rw [← hrun n i, h] at h1
    cases h1
  · rintro ⟨f, hf, h⟩
    refine hc ⟨f, hf, fun n => ⟨fun h1 => (h n).1 ?_, fun h1 => (h n).2 ?_⟩⟩
    · refine hreach n 0 h1 Γ'.cons [] ?_
      rw [trList, trNat_zero]
      rfl
    · refine hreach n 1 h1 Γ'.bit1 [Γ'.cons] ?_
      rw [trList, trNat, Nat.cast_one]
      rfl

end ObservationBoundary.Meta.MatrixTermination
