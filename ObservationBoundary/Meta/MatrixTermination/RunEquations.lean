/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.QueueMachine
import ObservationBoundary.Meta.MatrixTermination.StringRewriting

set_option autoImplicit false

/-!
# The run of a queue machine as a list of equations between sums of words

The cells of a run are its steps. One letter goes from a cell to the next cell, one letter goes back, and one
letter goes from a cell to the place of the letters that the machine writes at that step. The other letters
test the state, the first letter of the queue, the start and the end. The equations are local. In every monoid
they give the state, the queue and the place of the writing at each step (`run_in_monoid`). A run that ends
after `T` steps gives matrices of dimension `T + 1` with the entries zero and one (`solution_of_run`).

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## The run in a monoid -/

section MonoidRun

variable {Q A : Type} {𝓜 : Type*} [Monoid 𝓜]

/-- Let the elements `t q`, `s a`, `x`, `u` and `d` of a monoid satisfy the equations of the machine
for each state other than `z₀`, and the equations of the start. As long as the machine has not reached `z₀`,
the element `d x ^ i` knows the state, the letters of the queue and the length of the queue at step `i`. -/
theorem run_in_monoid (M : QueueMachine Q A) (z₀ : Q) {t : Q → 𝓜} {s : A → 𝓜} {x u d : 𝓜}
    (h1 : ∀ q a, q ≠ z₀ → t q * s a * x * t (M.next q a) = t q * s a * x)
    (h2 : ∀ q a, q ≠ z₀ → t q * s a * x * u = t q * s a * u * x ^ (M.out q a).length)
    (h3 : ∀ q a, q ≠ z₀ → ∀ r b, (M.out q a)[r]? = some b →
      t q * s a * u * x ^ r * s b = t q * s a * u * x ^ r)
    {q₀ : Q} {w : List A} (d1 : d * t q₀ = d) (d2 : d * u = d * x ^ w.length)
    (d3 : ∀ r b, w[r]? = some b → d * x ^ r * s b = d * x ^ r) (hne : ∀ i, (M.run (q₀, w) i).2 ≠ [])
    (i : ℕ) (hi : ∀ j < i, (M.run (q₀, w) j).1 ≠ z₀) :
    d * x ^ i * t (M.run (q₀, w) i).1 = d * x ^ i ∧
      d * x ^ i * u = d * x ^ (i + (M.run (q₀, w) i).2.length) ∧
        ∀ r b, (M.run (q₀, w) i).2[r]? = some b → d * x ^ (i + r) * s b = d * x ^ (i + r) := by
  induction i with
  | zero =>
    refine ⟨?_, ?_, fun r b hb => ?_⟩
    · rw [pow_zero, mul_one]
      exact d1
    · rw [pow_zero, mul_one, Nat.zero_add]
      exact d2
    · rw [Nat.zero_add]
      exact d3 r b hb
  | succ i ih =>
    obtain ⟨e1, e2, e3⟩ := ih fun j hj => hi j (Nat.lt_succ_of_lt hj)
    have hz := hi i (Nat.lt_succ_self i)
    have hn := hne i
    rw [QueueMachine.run_succ]
    generalize M.run (q₀, w) i = c at e1 e2 e3 hz hn
    obtain ⟨q, v⟩ := c
    cases v with
    | nil => exact absurd rfl hn
    | cons a v =>
      have e4 : d * x ^ i * s a = d * x ^ i := e3 0 a rfl
      have e5 : d * x ^ i * (t q * s a) = d * x ^ i := by rw [← mul_assoc, e1, e4]
      have e6 : ∀ y : 𝓜, d * x ^ i * y = d * x ^ i * (t q * s a * y) := fun y => by
        rw [← mul_assoc, e5]
      have hz' : q ≠ z₀ := hz
      show d * x ^ (i + 1) * t (M.next q a) = d * x ^ (i + 1) ∧
        d * x ^ (i + 1) * u = d * x ^ (i + 1 + (v ++ M.out q a).length) ∧
          ∀ r b, (v ++ M.out q a)[r]? = some b → d * x ^ (i + 1 + r) * s b = d * x ^ (i + 1 + r)
      refine ⟨?_, ?_, fun r b hb => ?_⟩
      · rw [pow_succ, ← mul_assoc, mul_assoc (d * x ^ i), e6 (x * t (M.next q a)), e6 x,
          ← mul_assoc (t q * s a), h1 q a hz']
      · have e7 : d * x ^ i * u = d * x ^ (i + (v.length + 1)) := e2
        rw [pow_succ, ← mul_assoc, mul_assoc (d * x ^ i), e6 (x * u), ← mul_assoc (t q * s a), h2 q a hz',
          mul_assoc (t q * s a), ← e6, ← mul_assoc, e7, mul_assoc, ← pow_add, List.length_append]
        congr 2
        omega
      · by_cases hr : r < v.length
        · rw [List.getElem?_append_left hr] at hb
          have h4 := e3 (r + 1) b hb
          rwa [show i + (r + 1) = i + 1 + r by omega] at h4
        · rw [List.getElem?_append_right (by omega)] at hb
          have e7 : d * x ^ i * u = d * x ^ (i + (v.length + 1)) := e2
          have e8 : d * x ^ (i + 1 + r) = d * x ^ i * (u * x ^ (r - v.length)) := by
            rw [← mul_assoc, e7, mul_assoc, ← pow_add]
            congr 2
            omega
          rw [e8, e6, mul_assoc, ← mul_assoc (t q * s a), h3 q a hz' _ b hb]

end MonoidRun

/-! ## Equations between sums of words in the letters `s - 1` -/

/-- The positive words of a sum. -/
def posS (B : List (List ℕ)) : List (List ℕ) := B.flatMap fun w => (expand w).1

/-- The negative words of a sum. -/
def negS (B : List (List ℕ)) : List (List ℕ) := B.flatMap fun w => (expand w).2

/-- The equation between the sum of the words in `B` and the sum of the words in `C`, where a letter `s` in a
word stands for `s - 1`. Both sides are nonempty. -/
def relE (B C : List (List ℕ)) : Equation ℕ :=
  ([] :: (posS B ++ negS C), [] :: (posS C ++ negS B))

section Sums

variable {R : Type*} [CommSemiring R] {D : ℕ}

theorem sumW_append (μ : ℕ → Matrix (Fin D) (Fin D) R) (u v : List (List ℕ)) :
    sumW μ (u ++ v) = sumW μ u + sumW μ v := by
  unfold sumW
  rw [List.map_append, List.sum_append]

theorem sumW_posS (b : ℕ → Matrix (Fin D) (Fin D) R) (B : List (List ℕ)) :
    sumW (fun s => 1 + b s) (posS B) =
      sumW (fun s => 1 + b s) (negS B) + (B.map (matW b)).sum := by
  induction B with
  | nil => exact (add_zero _).symm
  | cons w B ih =>
    show sumW _ ((expand w).1 ++ posS B) = sumW _ ((expand w).2 ++ negS B) + _
    rw [sumW_append, sumW_append, ih, sum_expand, List.map_cons, List.sum_cons]
    abel

/-- Matrices `1 + b s` solve the equation if the two sums of the words in the matrices `b s` are equal. -/
theorem relE_of_sum {b : ℕ → Matrix (Fin D) (Fin D) R} {B C : List (List ℕ)}
    (h : (B.map (matW b)).sum = (C.map (matW b)).sum) :
    sumW (fun s => 1 + b s) (relE B C).1 = sumW (fun s => 1 + b s) (relE B C).2 := by
  show 1 + sumW _ (posS B ++ negS C) = 1 + sumW _ (posS C ++ negS B)
  rw [sumW_append, sumW_append, sumW_posS, sumW_posS, h]
  abel

end Sums

section Front

variable {K : Type*} [Field K] {D : ℕ} {F : Matrix (Fin D) (Fin D) K}
  {a : ℕ → Matrix (Fin D) (Fin D) K}

/-- The matrix of `s - 1` behind `F`. -/
def behind (F : Matrix (Fin D) (Fin D) K) (a : ℕ → Matrix (Fin D) (Fin D) K) (s : ℕ) :
    Matrix (Fin D) (Fin D) K := F * a s - F

theorem front_behind (hF : F * F = F) (s : ℕ) : F * behind F a s = behind F a s := by
  rw [behind, mul_sub, ← mul_assoc, hF]

theorem behind_front (hF : F * F = F) {s : ℕ} (hs : F * a s * F = F * a s) :
    behind F a s * F = behind F a s := by
  rw [behind, sub_mul, hs, hF]

/-- The words in the matrices `corner` behind `F` are the words in the matrices `behind`. -/
theorem front_matW (hF : F * F = F) {w : List ℕ} (hw : ∀ s ∈ w, F * a s * F = F * a s) :
    F * matW (corner F a) w = F * matW (behind F a) w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have h1 := behind_front hF (hw s List.mem_cons_self)
    show F * (corner F a s * matW (corner F a) w) = F * (behind F a s * matW (behind F a) w)
    have h2 : F * corner F a s = behind F a s := front_corner hF s
    rw [← mul_assoc, ← mul_assoc, h2, front_behind hF, ← h1, mul_assoc, mul_assoc,
      ih fun s hs => hw s (List.mem_cons_of_mem _ hs)]

/-- An equation `relE` behind `F` is an equation between the two sums of words. -/
theorem sum_of_relE (hF : F * F = F) {B C : List (List ℕ)}
    (hB : ∀ w ∈ B, ∀ s ∈ w, F * a s * F = F * a s) (hC : ∀ w ∈ C, ∀ s ∈ w, F * a s * F = F * a s)
    (h : F * sumW a (relE B C).1 = F * sumW a (relE B C).2) :
    (B.map fun w => F * matW (behind F a) w).sum = (C.map fun w => F * matW (behind F a) w).sum := by
  have key : ∀ B : List (List ℕ), (∀ w ∈ B, ∀ s ∈ w, F * a s * F = F * a s) →
      F * sumW a (posS B) - F * sumW a (negS B) = (B.map fun w => F * matW (behind F a) w).sum := by
    intro B hB
    induction B with
    | nil =>
      show F * 0 - F * 0 = 0
      rw [sub_self]
    | cons w B ih =>
      have h1 := front_expand hF (hB w List.mem_cons_self)
      rw [front_matW hF (hB w List.mem_cons_self)] at h1
      show F * sumW a ((expand w).1 ++ posS B) - F * sumW a ((expand w).2 ++ negS B) = _
      rw [sumW_append, sumW_append, mul_add, mul_add, List.map_cons, List.sum_cons, ← h1,
        ← ih fun w hw => hB w (List.mem_cons_of_mem _ hw)]
      abel
  have h1 : F * (1 + sumW a (posS B ++ negS C)) = F * (1 + sumW a (posS C ++ negS B)) := h
  rw [sumW_append, sumW_append, mul_add, mul_add, mul_add, mul_add] at h1
  rw [← key B hB, ← key C hC, sub_eq_sub_iff_add_eq_add]
  exact add_left_cancel h1

end Front

/-! ## The equations of a machine and a start word -/

/-- The name of the test of a state. -/
def stateN (i : ℕ) : ℕ := 2 * i + 9

/-- The name of the test of a letter. -/
def letterN (i : ℕ) : ℕ := 2 * i + 10

/-- The equations of the cells. The letters are `0` for the step to the next cell, `1` for the step back, `2`
for the start, `3` for the end, `4` for all later cells, `5` for all earlier cells, and `6`, `7` for two
colours. -/
def shiftEqs : List (Equation ℕ) :=
  [relE [[0, 1], [3]] [[]], relE [[1, 0], [2]] [[]], relE [[2, 1]] [], relE [[0, 2]] [],
    relE [[6], [7]] [[]], relE [[6, 6]] [[6]], relE [[6, 0, 6]] [], relE [[7, 0, 7]] [],
    relE [[6, 1, 6]] [], relE [[7, 1, 7]] [], relE [[4]] [[0], [0, 4]], relE [[5]] [[1], [5, 1]]]

/-- The equations for a word `v` that stands at the cells behind the word `p`. -/
def writeEqs (p v : List ℕ) : List (Equation ℕ) :=
  (List.range v.length).map fun r =>
    relE [p ++ (List.replicate r 0 ++ [letterN (v.getD r 0)])] [p ++ List.replicate r 0]

section Machine

variable {Q A : Type} (M : QueueMachine Q A) (nq : Q → ℕ) (nm : A → ℕ)

/-- The equations of one step in the state `q` with the first letter `a`. The letter `8` goes to the place of
the writing. -/
def moveEqs (q : Q) (a : A) : List (Equation ℕ) :=
  relE [[stateN (nq q), letterN (nm a), 0, stateN (nq (M.next q a))]] [[stateN (nq q), letterN (nm a), 0]] ::
    relE [[stateN (nq q), letterN (nm a), 0, 8]]
      [[stateN (nq q), letterN (nm a), 8] ++ List.replicate (M.out q a).length 0] ::
        writeEqs [stateN (nq q), letterN (nm a), 8] ((M.out q a).map nm)

open scoped Classical in
/-- The equations of the machine. The run may end in the state `z₀` only. -/
noncomputable def machineEqs (z₀ : Q) (Ql : List Q) (Al : List A) : List (Equation ℕ) :=
  Ql.flatMap fun q => if q = z₀ then [] else
    relE [[stateN (nq q), 3]] [] :: Al.flatMap fun a => moveEqs M nq nm q a

/-- The equations of the start state and of the start word, given by the names of its letters. -/
def startEqs (i : ℕ) (v : List ℕ) : List (Equation ℕ) :=
  relE [[2, stateN i]] [[2]] :: relE [[2, 8]] [[2] ++ List.replicate v.length 0] :: writeEqs [2] v

/-- The equations of the machine and the start word. -/
noncomputable def runEqs (z₀ q₀ : Q) (Ql : List Q) (Al : List A) (v : List ℕ) : List (Equation ℕ) :=
  shiftEqs ++ machineEqs M nq nm z₀ Ql Al ++ startEqs (nq q₀) v

/-- The names in the equations. -/
def runNames (Ql : List Q) (Al : List A) : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8] ++ (Ql.map fun q => stateN (nq q)) ++ Al.map fun a => letterN (nm a)

theorem relE_nonempty (B C : List (List ℕ)) : (relE B C).1 ≠ [] ∧ (relE B C).2 ≠ [] :=
  ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩

/-- Each equation has the form `relE`. -/
theorem runEqs_form {z₀ q₀ : Q} {Ql : List Q} {Al : List A} {v : List ℕ} {e : Equation ℕ}
    (he : e ∈ runEqs M nq nm z₀ q₀ Ql Al v) : ∃ B C, e = relE B C := by
  have hw : ∀ p v, ∀ e ∈ writeEqs p v, ∃ B C, e = relE B C := by
    intro p v e he
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
    exact ⟨_, _, rfl⟩
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_append.1 he with he | he
    · simp only [shiftEqs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨_, _, rfl⟩
    · obtain ⟨q, _, he⟩ := List.mem_flatMap.1 he
      split_ifs at he with hq
      · cases he
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨_, _, rfl⟩
        · obtain ⟨a, _, he⟩ := List.mem_flatMap.1 he
          rcases List.mem_cons.1 he with rfl | he
          · exact ⟨_, _, rfl⟩
          · rcases List.mem_cons.1 he with rfl | he
            · exact ⟨_, _, rfl⟩
            · exact hw _ _ e he
  · rcases List.mem_cons.1 he with rfl | he
    · exact ⟨_, _, rfl⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨_, _, rfl⟩
      · exact hw _ _ e he

end Machine

/-! ## Partial functions on the cells -/

section Cells

variable {R : Type*} [CommSemiring R] (T : ℕ)

/-- The matrix of a partial function on the cells `0, …, T`. -/
def pfM (f : ℕ → Option ℕ) : Matrix (Fin (T + 1)) (Fin (T + 1)) R :=
  Matrix.of fun i j => if f i = some (j : ℕ) then 1 else 0

variable {T}

theorem pfM_mul {f g : ℕ → Option ℕ} (hf : ∀ i ≤ T, ∀ j, f i = some j → j ≤ T) :
    (pfM T f * pfM T g : Matrix (Fin (T + 1)) (Fin (T + 1)) R) = pfM T fun i => (f i).bind g := by
  ext i j
  rw [Matrix.mul_apply]
  show ∑ k : Fin (T + 1), (if f i = some (k : ℕ) then (1 : R) else 0) * (if g k = some (j : ℕ) then 1 else 0)
    = if (f i).bind g = some (j : ℕ) then 1 else 0
  cases h : f i with
  | none =>
    rw [Finset.sum_eq_zero fun k _ => by rw [if_neg (by simp), zero_mul]]
    exact (if_neg (by simp)).symm
  | some k =>
    have hk := hf i (Nat.lt_succ_iff.1 i.2) k h
    rw [Finset.sum_eq_single (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (T + 1))]
    · rw [if_pos rfl, one_mul]
      rfl
    · intro m _ hm
      rw [if_neg fun h1 => hm (Fin.ext (Option.some.inj h1).symm), zero_mul]
    · intro h1
      exact absurd (Finset.mem_univ _) h1

theorem pfM_some : (pfM T some : Matrix (Fin (T + 1)) (Fin (T + 1)) R) = 1 := by
  ext i j
  show (if some (i : ℕ) = some (j : ℕ) then (1 : R) else 0) = _
  rw [Matrix.one_apply]
  exact if_congr ⟨fun h => Fin.ext (Option.some.inj h), fun h => by rw [h]⟩ rfl rfl

theorem pfM_congr {f g : ℕ → Option ℕ} (h : ∀ i ≤ T, f i = g i) :
    (pfM T f : Matrix (Fin (T + 1)) (Fin (T + 1)) R) = pfM T g := by
  ext i j
  show (if f i = some (j : ℕ) then (1 : R) else 0) = if g i = some (j : ℕ) then 1 else 0
  rw [h i (Nat.lt_succ_iff.1 i.2)]

theorem pfM_none {f : ℕ → Option ℕ} (h : ∀ i ≤ T, f i = none) :
    (pfM T f : Matrix (Fin (T + 1)) (Fin (T + 1)) R) = 0 := by
  ext i j
  show (if f i = some (j : ℕ) then (1 : R) else 0) = 0
  rw [h i (Nat.lt_succ_iff.1 i.2), if_neg (by simp)]

/-- A row of the product with the matrix of a partial function on the left. -/
theorem pfM_mul_some {f : ℕ → Option ℕ} {N : Matrix (Fin (T + 1)) (Fin (T + 1)) R} {i k : Fin (T + 1)}
    (h : f i = some (k : ℕ)) (j : Fin (T + 1)) :
    ((pfM T f : Matrix (Fin (T + 1)) (Fin (T + 1)) R) * N) i j = N k j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · show (if f i = some (k : ℕ) then (1 : R) else 0) * N k j = N k j
    rw [if_pos h, one_mul]
  · intro m _ hm
    show (if f i = some (m : ℕ) then (1 : R) else 0) * N m j = 0
    rw [if_neg fun h1 => hm (Fin.ext (Option.some.inj (h1.symm.trans h))), zero_mul]
  · intro h1
    exact absurd (Finset.mem_univ _) h1

theorem pfM_mul_none {f : ℕ → Option ℕ} {N : Matrix (Fin (T + 1)) (Fin (T + 1)) R} {i : Fin (T + 1)}
    (h : f i = none) (j : Fin (T + 1)) :
    ((pfM T f : Matrix (Fin (T + 1)) (Fin (T + 1)) R) * N) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  show (if f i = some (m : ℕ) then (1 : R) else 0) * N m j = 0
  rw [h, if_neg (by simp), zero_mul]

/-- A column of the product with the matrix of a partial function on the right. -/
theorem mul_pfM_some {f : ℕ → Option ℕ} {N : Matrix (Fin (T + 1)) (Fin (T + 1)) R} {j k : Fin (T + 1)}
    (h : ∀ m : Fin (T + 1), f m = some (j : ℕ) ↔ m = k) (i : Fin (T + 1)) :
    (N * (pfM T f : Matrix (Fin (T + 1)) (Fin (T + 1)) R)) i j = N i k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · show N i k * (if f k = some (j : ℕ) then (1 : R) else 0) = N i k
    rw [if_pos ((h k).2 rfl), mul_one]
  · intro m _ hm
    show N i m * (if f m = some (j : ℕ) then (1 : R) else 0) = 0
    rw [if_neg fun h1 => hm ((h m).1 h1), mul_zero]
  · intro h1
    exact absurd (Finset.mem_univ _) h1

theorem mul_pfM_none {f : ℕ → Option ℕ} {N : Matrix (Fin (T + 1)) (Fin (T + 1)) R} {j : Fin (T + 1)}
    (h : ∀ m : Fin (T + 1), f m ≠ some (j : ℕ)) (i : Fin (T + 1)) :
    (N * (pfM T f : Matrix (Fin (T + 1)) (Fin (T + 1)) R)) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  show N i m * (if f m = some (j : ℕ) then (1 : R) else 0) = 0
  rw [if_neg (h m), mul_zero]

variable (R T) in
/-- The matrix of all later cells. -/
def laterM : Matrix (Fin (T + 1)) (Fin (T + 1)) R := Matrix.of fun i j => if i < j then 1 else 0

variable (R T) in
/-- The matrix of all earlier cells. -/
def earlierM : Matrix (Fin (T + 1)) (Fin (T + 1)) R := Matrix.of fun i j => if j < i then 1 else 0

/-- The later cells are the next cell and the cells after the next cell. -/
theorem later_eq {f : ℕ → Option ℕ} (hf : ∀ i, f i = if i + 1 ≤ T then some (i + 1) else none) :
    laterM R T = (pfM T f : Matrix (Fin (T + 1)) (Fin (T + 1)) R) + pfM T f * laterM R T := by
  ext i j
  have hj := Nat.lt_succ_iff.1 j.2
  rw [Matrix.add_apply]
  by_cases h : (i : ℕ) + 1 ≤ T
  · have h1 : f i = some (((⟨i + 1, Nat.lt_succ_of_le h⟩ : Fin (T + 1))) : ℕ) := by rw [hf, if_pos h]
    rw [pfM_mul_some h1]
    show (if i < j then (1 : R) else 0) = (if f i = some (j : ℕ) then 1 else 0) +
      if (⟨i + 1, Nat.lt_succ_of_le h⟩ : Fin (T + 1)) < j then 1 else 0
    rw [h1]
    simp only [Fin.lt_def, Option.some.injEq]
    by_cases h2 : (i : ℕ) + 1 = j
    · rw [if_pos (by omega), if_pos h2, if_neg (by omega), add_zero]
    · rw [if_neg h2, zero_add]
      by_cases h3 : (i : ℕ) < j
      · rw [if_pos h3, if_pos (by omega)]
      · rw [if_neg h3, if_neg (by omega)]
  · have h1 : f i = none := by rw [hf, if_neg h]
    rw [pfM_mul_none h1]
    show (if i < j then (1 : R) else 0) = (if f i = some (j : ℕ) then 1 else 0) + 0
    rw [h1, if_neg (by rw [Fin.lt_def]; omega), if_neg (by simp), add_zero]

/-- The earlier cells are the cell before and the cells before that one. -/
theorem earlier_eq {f : ℕ → Option ℕ} (hf : ∀ i, f i = if i = 0 then none else some (i - 1)) :
    earlierM R T = (pfM T f : Matrix (Fin (T + 1)) (Fin (T + 1)) R) + earlierM R T * pfM T f := by
  have back : ∀ k j : ℕ, f k = some j ↔ k = j + 1 := by
    intro k j
    rw [hf]
    by_cases hk : k = 0
    · rw [if_pos hk]
      constructor
      · intro h
        cases h
      · intro h
        omega
    · rw [if_neg hk, Option.some.injEq]
      omega
  ext i j
  have hi := Nat.lt_succ_iff.1 i.2
  rw [Matrix.add_apply]
  by_cases h : (j : ℕ) + 1 ≤ T
  · have h1 : ∀ m : Fin (T + 1), f m = some (j : ℕ) ↔ m = ⟨j + 1, Nat.lt_succ_of_le h⟩ := fun m => by
      rw [back, Fin.ext_iff]
    rw [mul_pfM_some h1]
    show (if j < i then (1 : R) else 0) = (if f i = some (j : ℕ) then 1 else 0) +
      if (⟨j + 1, Nat.lt_succ_of_le h⟩ : Fin (T + 1)) < i then 1 else 0
    simp only [Fin.lt_def, back]
    by_cases h2 : (i : ℕ) = j + 1
    · rw [if_pos (by omega), if_pos h2, if_neg (by omega), add_zero]
    · rw [if_neg h2, zero_add]
      by_cases h3 : (j : ℕ) < i
      · rw [if_pos h3, if_pos (by omega)]
      · rw [if_neg h3, if_neg (by omega)]
  · have h1 : ∀ m : Fin (T + 1), f m ≠ some (j : ℕ) := fun m hm => by
      have h2 := (back m j).1 hm
      have h3 := Nat.lt_succ_iff.1 m.2
      omega
    rw [mul_pfM_none h1]
    show (if j < i then (1 : R) else 0) = (if f i = some (j : ℕ) then 1 else 0) + 0
    rw [if_neg (by rw [Fin.lt_def]; omega), if_neg (h1 i), add_zero]

/-- The partial function of a word. -/
def walk (mv : ℕ → ℕ → Option ℕ) : List ℕ → ℕ → Option ℕ
  | [], i => some i
  | s :: w, i => (mv s i).bind (walk mv w)

theorem walk_append (mv : ℕ → ℕ → Option ℕ) (u v : List ℕ) (i : ℕ) :
    walk mv (u ++ v) i = (walk mv u i).bind (walk mv v) := by
  induction u generalizing i with
  | nil => rfl
  | cons s u ih =>
    show (mv s i).bind (walk mv (u ++ v)) = ((mv s i).bind (walk mv u)).bind (walk mv v)
    cases mv s i with
    | none => rfl
    | some j => exact ih j

/-- The matrix of a word is the matrix of its partial function. -/
theorem matW_pfM {mv : ℕ → ℕ → Option ℕ} (hmv : ∀ s, ∀ i ≤ T, ∀ j, mv s i = some j → j ≤ T)
    {b : ℕ → Matrix (Fin (T + 1)) (Fin (T + 1)) R} {w : List ℕ} (hb : ∀ s ∈ w, b s = pfM T (mv s)) :
    matW b w = pfM T (walk mv w) := by
  induction w with
  | nil => exact (pfM_some (R := R)).symm
  | cons s w ih =>
    show b s * matW b w = _
    rw [hb s List.mem_cons_self, ih fun s hs => hb s (List.mem_cons_of_mem _ hs), pfM_mul (hmv s)]
    rfl

end Cells

/-! ## The matrices of a run that ends -/

section Solution

variable {Q A : Type} (M : QueueMachine Q A) (nq : Q → ℕ) (nm : A → ℕ)

/-- The motion of the letters on the cells of the run of `c` with the last cell `T`. -/
def cellMv (c : Q × List A) (T s i : ℕ) : Option ℕ :=
  if s = 0 then (if i + 1 ≤ T then some (i + 1) else none)
  else if s = 1 then (if i = 0 then none else some (i - 1))
  else if s = 2 then (if i = 0 then some 0 else none)
  else if s = 3 then (if i = T then some i else none)
  else if s = 6 then (if i % 2 = 0 then some i else none)
  else if s = 7 then (if i % 2 = 0 then none else some i)
  else if s = 8 then
    (if i + (M.run c i).2.length ≤ T then some (i + (M.run c i).2.length) else none)
  else if s % 2 = 1 then (if stateN (nq (M.run c i).1) = s then some i else none)
  else (if ((M.run c i).2.head?.map fun a => letterN (nm a)) = some s then some i else none)

theorem cellMv_le {c : Q × List A} {T : ℕ} (s : ℕ) {i : ℕ} (hi : i ≤ T) {j : ℕ}
    (h : cellMv M nq nm c T s i = some j) : j ≤ T := by
  have key : ∀ (p : Prop) [Decidable p] (k : ℕ), (p → k ≤ T) →
      (if p then some k else none) = some j → j ≤ T := by
    intro p _ k hk h
    by_cases hp : p
    · rw [if_pos hp] at h
      exact Option.some.inj h ▸ hk hp
    · rw [if_neg hp] at h
      cases h
  have key' : ∀ (p : Prop) [Decidable p] (k : ℕ), (¬ p → k ≤ T) →
      (if p then none else some k) = some j → j ≤ T := by
    intro p _ k hk h
    by_cases hp : p
    · rw [if_pos hp] at h
      cases h
    · rw [if_neg hp] at h
      exact Option.some.inj h ▸ hk hp
  unfold cellMv at h
  by_cases h0 : s = 0
  · rw [if_pos h0] at h
    exact key _ _ (fun h => h) h
  rw [if_neg h0] at h
  by_cases h1 : s = 1
  · rw [if_pos h1] at h
    exact key' _ _ (fun _ => by omega) h
  rw [if_neg h1] at h
  by_cases h2 : s = 2
  · rw [if_pos h2] at h
    exact key _ _ (fun _ => Nat.zero_le _) h
  rw [if_neg h2] at h
  by_cases h3 : s = 3
  · rw [if_pos h3] at h
    exact key _ _ (fun _ => hi) h
  rw [if_neg h3] at h
  by_cases h6 : s = 6
  · rw [if_pos h6] at h
    exact key _ _ (fun _ => hi) h
  rw [if_neg h6] at h
  by_cases h7 : s = 7
  · rw [if_pos h7] at h
    exact key' _ _ (fun _ => hi) h
  rw [if_neg h7] at h
  by_cases h8 : s = 8
  · rw [if_pos h8] at h
    exact key _ _ (fun h => h) h
  rw [if_neg h8] at h
  by_cases h9 : s % 2 = 1
  · rw [if_pos h9] at h
    exact key _ _ (fun _ => hi) h
  · rw [if_neg h9] at h
    exact key _ _ (fun _ => hi) h

variable {R : Type*} [CommSemiring R]

/-- The matrices of the letters: partial functions, and the two triangles for the later and the earlier
cells. -/
def cellM (c : Q × List A) (T s : ℕ) : Matrix (Fin (T + 1)) (Fin (T + 1)) R :=
  if s = 4 then laterM R T
  else if s = 5 then earlierM R T
  else pfM T (cellMv M nq nm c T s)

theorem cellM_word {c : Q × List A} {T : ℕ} {w : List ℕ} (hw : ∀ s ∈ w, s ≠ 4 ∧ s ≠ 5) :
    matW (cellM M nq nm c T : ℕ → Matrix (Fin (T + 1)) (Fin (T + 1)) R) w =
      pfM T (walk (cellMv M nq nm c T) w) := by
  refine matW_pfM (fun s i hi j h => cellMv_le M nq nm s hi h) fun s hs => ?_
  rw [cellM, if_neg (hw s hs).1, if_neg (hw s hs).2]

theorem walk_replicate {c : Q × List A} {T : ℕ} (r i : ℕ) (hi : i ≤ T) :
    walk (cellMv M nq nm c T) (List.replicate r 0) i = if i + r ≤ T then some (i + r) else none := by
  induction r generalizing i with
  | zero => exact (if_pos hi).symm
  | succ r ih =>
    show (cellMv M nq nm c T 0 i).bind (walk (cellMv M nq nm c T) (List.replicate r 0)) = _
    have h0 : cellMv M nq nm c T 0 i = if i + 1 ≤ T then some (i + 1) else none := by
      rw [cellMv, if_pos rfl]
    rw [h0]
    by_cases h : i + 1 ≤ T
    · rw [if_pos h, Option.bind_some, ih _ h]
      by_cases h' : i + (r + 1) ≤ T
      · rw [if_pos h', if_pos (by omega)]
        congr 1
        omega
      · rw [if_neg h', if_neg (by omega)]
    · rw [if_neg h, if_neg (by omega)]
      rfl

theorem cellMv_state {c : Q × List A} {T : ℕ} (k i : ℕ) :
    cellMv M nq nm c T (stateN k) i = if nq (M.run c i).1 = k then some i else none := by
  have h : ∀ m, m < 9 → stateN k ≠ m := fun m hm => by unfold stateN; omega
  rw [cellMv, if_neg (h 0 (by omega)), if_neg (h 1 (by omega)), if_neg (h 2 (by omega)),
    if_neg (h 3 (by omega)), if_neg (h 6 (by omega)), if_neg (h 7 (by omega)), if_neg (h 8 (by omega)),
    if_pos (by unfold stateN; omega)]
  exact if_congr (by unfold stateN; omega) rfl rfl

theorem cellMv_letter {c : Q × List A} {T : ℕ} (k i : ℕ) :
    cellMv M nq nm c T (letterN k) i = if ((M.run c i).2.head?.map nm) = some k then some i else none := by
  have h : ∀ m, m < 9 → letterN k ≠ m := fun m hm => by unfold letterN; omega
  rw [cellMv, if_neg (h 0 (by omega)), if_neg (h 1 (by omega)), if_neg (h 2 (by omega)),
    if_neg (h 3 (by omega)), if_neg (h 6 (by omega)), if_neg (h 7 (by omega)), if_neg (h 8 (by omega)),
    if_neg (by unfold letterN; omega)]
  refine if_congr ?_ rfl rfl
  cases (M.run c i).2.head? with
  | none => simp
  | some a =>
    simp only [Option.map_some, Option.some.injEq]
    unfold letterN
    omega

theorem cellMv_eight {c : Q × List A} {T : ℕ} (i : ℕ) :
    cellMv M nq nm c T 8 i =
      if i + (M.run c i).2.length ≤ T then some (i + (M.run c i).2.length) else none := by
  rw [cellMv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos rfl]

variable {M nq nm}

/-- The letters of the queue at step `i` are the first letters at the later steps. -/
theorem head_later {c : Q × List A} {i r : ℕ} {b : A} (h : (M.run c i).2[r]? = some b) :
    (M.run c (i + r)).2.head? = some b := by
  induction r generalizing i with
  | zero =>
    rw [Nat.add_zero, List.head?_eq_getElem?]
    exact h
  | succ r ih =>
    rw [show i + (r + 1) = i + 1 + r by omega]
    refine ih ?_
    rw [QueueMachine.run_succ]
    generalize M.run c i = e at h
    obtain ⟨q, v⟩ := e
    cases v with
    | nil => cases h
    | cons a v =>
      have h1 : v[r]? = some b := h
      have h2 : r < v.length := (List.getElem?_eq_some_iff.1 h1).1
      show (v ++ M.out q a)[r]? = some b
      rw [List.getElem?_append_left h2, h1]

variable {z₀ q₀ : Q} {w : List A} {T : ℕ}

/-- Let the machine be in the state `z₀` at step `T`. The matrices `1 + cellM` of dimension `T + 1`
solve all equations. -/
theorem solution_of_run (hnq : Function.Injective nq) (hnm : Function.Injective nm)
    (hT : (M.run (q₀, w) T).1 = z₀) (Ql : List Q) (Al : List A) :
    ∀ e ∈ runEqs M nq nm z₀ q₀ Ql Al (w.map nm),
      sumW (fun s => 1 + (cellM M nq nm (q₀, w) T s : Matrix (Fin (T + 1)) (Fin (T + 1)) R)) e.1 =
        sumW (fun s => 1 + (cellM M nq nm (q₀, w) T s : Matrix (Fin (T + 1)) (Fin (T + 1)) R)) e.2 := by
  classical
  -- words without the two triangles
  have good : ∀ B C : List ℕ, (∀ s ∈ B, s ≠ 4 ∧ s ≠ 5) → (∀ s ∈ C, s ≠ 4 ∧ s ≠ 5) →
      (∀ i ≤ T, walk (cellMv M nq nm (q₀, w) T) B i = walk (cellMv M nq nm (q₀, w) T) C i) →
      sumW (fun s => 1 + (cellM M nq nm (q₀, w) T s : Matrix (Fin (T + 1)) (Fin (T + 1)) R))
        (relE [B] [C]).1 =
          sumW (fun s => 1 + (cellM M nq nm (q₀, w) T s : Matrix (Fin (T + 1)) (Fin (T + 1)) R))
            (relE [B] [C]).2 := by
    intro B C hB hC h
    refine relE_of_sum ?_
    rw [List.map_singleton, List.map_singleton, List.sum_singleton, List.sum_singleton,
      cellM_word M nq nm hB, cellM_word M nq nm hC, pfM_congr h]
  have zero : ∀ B : List ℕ, (∀ s ∈ B, s ≠ 4 ∧ s ≠ 5) →
      (∀ i ≤ T, walk (cellMv M nq nm (q₀, w) T) B i = none) →
      sumW (fun s => 1 + (cellM M nq nm (q₀, w) T s : Matrix (Fin (T + 1)) (Fin (T + 1)) R))
        (relE [B] []).1 =
          sumW (fun s => 1 + (cellM M nq nm (q₀, w) T s : Matrix (Fin (T + 1)) (Fin (T + 1)) R))
            (relE [B] []).2 := by
    intro B hB h
    refine relE_of_sum ?_
    rw [List.map_singleton, List.map_nil, List.sum_singleton, List.sum_nil, cellM_word M nq nm hB,
      pfM_none h]
  have hS : ∀ k, stateN k ≠ 4 ∧ stateN k ≠ 5 := fun k => by unfold stateN; omega
  have hA : ∀ k, letterN k ≠ 4 ∧ letterN k ≠ 5 := fun k => by unfold letterN; omega
  have hrep : ∀ r, ∀ s ∈ List.replicate r 0, s ≠ 4 ∧ s ≠ 5 := fun r s hs => by
    rw [List.eq_of_mem_replicate hs]
    omega
  -- the letters that stand behind a word
  have write : ∀ (p v : List ℕ), (∀ s ∈ p, s ≠ 4 ∧ s ≠ 5) →
      (∀ i ≤ T, ∀ j, walk (cellMv M nq nm (q₀, w) T) p i = some j → j ≤ T ∧
        ∀ r k, v[r]? = some k → j + r ≤ T →
          ((M.run (q₀, w) (j + r)).2.head?.map nm) = some k) →
      ∀ e ∈ writeEqs p v,
        sumW (fun s => 1 + (cellM M nq nm (q₀, w) T s : Matrix (Fin (T + 1)) (Fin (T + 1)) R)) e.1 =
          sumW (fun s => 1 + (cellM M nq nm (q₀, w) T s : Matrix (Fin (T + 1)) (Fin (T + 1)) R)) e.2 := by
    intro p v hp h e he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
    have hr' := List.mem_range.1 hr
    refine good _ _ (fun s hs => ?_) (fun s hs => ?_) fun i hi => ?_
    · rcases List.mem_append.1 hs with hs | hs
      · exact hp s hs
      · rcases List.mem_append.1 hs with hs | hs
        · exact hrep r s hs
        · rw [List.mem_singleton.1 hs]
          exact hA _
    · rcases List.mem_append.1 hs with hs | hs
      · exact hp s hs
      · exact hrep r s hs
    · rw [walk_append, walk_append]
      cases hj : walk (cellMv M nq nm (q₀, w) T) p i with
      | none => rfl
      | some j =>
        obtain ⟨h1, h2⟩ := h i hi j hj
        rw [Option.bind_some, Option.bind_some, walk_append, walk_replicate M nq nm r j h1]
        by_cases h3 : j + r ≤ T
        · rw [if_pos h3, Option.bind_some]
          show (cellMv M nq nm (q₀, w) T (letterN (v.getD r 0)) (j + r)).bind some = _
          have h4 : v[r]? = some (v.getD r 0) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr']
            rfl
          rw [cellMv_letter, if_pos (h2 r _ h4 h3)]
          rfl
        · rw [if_neg h3]
          rfl
  intro e he
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_append.1 he with he | he
    · -- the equations of the cells
      have hpf : ∀ s, s ≠ 4 → s ≠ 5 → (cellM M nq nm (q₀, w) T s : Matrix (Fin (T + 1)) (Fin (T + 1)) R) =
          pfM T (cellMv M nq nm (q₀, w) T s) := fun s h1 h2 => by
        rw [cellM, if_neg h1, if_neg h2]
      have hw2 : ∀ s r : ℕ, s ≠ 4 → s ≠ 5 → r ≠ 4 → r ≠ 5 → ∀ m ∈ [s, r], m ≠ 4 ∧ m ≠ 5 := by
        intro s r h1 h2 h3 h4 m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
      have hw3 : ∀ s r k : ℕ, s ≠ 4 → s ≠ 5 → r ≠ 4 → r ≠ 5 → k ≠ 4 → k ≠ 5 →
          ∀ m ∈ [s, r, k], m ≠ 4 ∧ m ≠ 5 := by
        intro s r k h1 h2 h3 h4 h5 h6 m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
      simp only [shiftEqs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine relE_of_sum ?_
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [cellM_word M nq nm (hw2 0 1 (by omega) (by omega) (by omega) (by omega)), matW_single,
          hpf 3 (by omega) (by omega), matW_nil, ← pfM_some]
        ext i j
        have hi := Nat.lt_succ_iff.1 i.2
        show (if walk (cellMv M nq nm (q₀, w) T) [0, 1] i = some (j : ℕ) then (1 : R) else 0) +
          (if cellMv M nq nm (q₀, w) T 3 i = some (j : ℕ) then 1 else 0) =
            if some (i : ℕ) = some (j : ℕ) then 1 else 0
        by_cases h : (i : ℕ) + 1 ≤ T
        · have h1 : walk (cellMv M nq nm (q₀, w) T) [0, 1] i = some (i : ℕ) := by
            simp [walk, cellMv, h]
          have h2 : cellMv M nq nm (q₀, w) T 3 i = none := by
            simp [cellMv, show (i : ℕ) ≠ T by omega]
          rw [h1, h2, if_neg (by simp : ¬ (none : Option ℕ) = some (j : ℕ)), add_zero]
        · have h1 : walk (cellMv M nq nm (q₀, w) T) [0, 1] i = none := by
            simp [walk, cellMv, h]
          have h2 : cellMv M nq nm (q₀, w) T 3 i = some (i : ℕ) := by
            simp [cellMv, show (i : ℕ) = T by omega]
          rw [h1, h2, if_neg (by simp : ¬ (none : Option ℕ) = some (j : ℕ)), zero_add]
      · refine relE_of_sum ?_
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [cellM_word M nq nm (hw2 1 0 (by omega) (by omega) (by omega) (by omega)), matW_single,
          hpf 2 (by omega) (by omega), matW_nil, ← pfM_some]
        ext i j
        have hi := Nat.lt_succ_iff.1 i.2
        show (if walk (cellMv M nq nm (q₀, w) T) [1, 0] i = some (j : ℕ) then (1 : R) else 0) +
          (if cellMv M nq nm (q₀, w) T 2 i = some (j : ℕ) then 1 else 0) =
            if some (i : ℕ) = some (j : ℕ) then 1 else 0
        by_cases h : (i : ℕ) = 0
        · have h1 : walk (cellMv M nq nm (q₀, w) T) [1, 0] i = none := by
            simp [walk, cellMv, h]
          have h2 : cellMv M nq nm (q₀, w) T 2 i = some (i : ℕ) := by
            simp [cellMv, h]
          rw [h1, h2, if_neg (by simp : ¬ (none : Option ℕ) = some (j : ℕ)), zero_add]
        · have h1 : walk (cellMv M nq nm (q₀, w) T) [1, 0] i = some (i : ℕ) := by
            simp [walk, cellMv, h, show (i : ℕ) - 1 + 1 = i by omega, hi]
          have h2 : cellMv M nq nm (q₀, w) T 2 i = none := by
            simp [cellMv, h]
          rw [h1, h2, if_neg (by simp : ¬ (none : Option ℕ) = some (j : ℕ)), add_zero]
      · refine zero _ (hw2 2 1 (by omega) (by omega) (by omega) (by omega)) fun i hi => ?_
        by_cases h : i = 0 <;> simp [walk, cellMv, h]
      · refine zero _ (hw2 0 2 (by omega) (by omega) (by omega) (by omega)) fun i hi => ?_
        by_cases h : i + 1 ≤ T <;> simp [walk, cellMv, h]
      · refine relE_of_sum ?_
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [matW_single, matW_single, hpf 6 (by omega) (by omega), hpf 7 (by omega) (by omega), matW_nil,
          ← pfM_some]
        ext i j
        show (if cellMv M nq nm (q₀, w) T 6 i = some (j : ℕ) then (1 : R) else 0) +
          (if cellMv M nq nm (q₀, w) T 7 i = some (j : ℕ) then 1 else 0) =
            if some (i : ℕ) = some (j : ℕ) then 1 else 0
        by_cases h : (i : ℕ) % 2 = 0
        · have h1 : cellMv M nq nm (q₀, w) T 6 i = some (i : ℕ) := by simp [cellMv, h]
          have h2 : cellMv M nq nm (q₀, w) T 7 i = none := by simp [cellMv, h]
          rw [h1, h2, if_neg (by simp : ¬ (none : Option ℕ) = some (j : ℕ)), add_zero]
        · have h1 : cellMv M nq nm (q₀, w) T 6 i = none := by simp [cellMv, h]
          have h2 : cellMv M nq nm (q₀, w) T 7 i = some (i : ℕ) := by simp [cellMv, h]
          rw [h1, h2, if_neg (by simp : ¬ (none : Option ℕ) = some (j : ℕ)), zero_add]
      · refine good _ _ (hw2 6 6 (by omega) (by omega) (by omega) (by omega)) (fun s hs => ?_)
          fun i hi => ?_
        · rw [List.mem_singleton.1 hs]
          omega
        · by_cases h : i % 2 = 0 <;> simp [walk, cellMv, h]
      · refine zero _ (hw3 6 0 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          fun i hi => ?_
        by_cases h : i % 2 = 0
        · by_cases h' : i + 1 ≤ T
          · simp [walk, cellMv, h, h', show ¬ (i + 1) % 2 = 0 by omega]
          · simp [walk, cellMv, h, h']
        · simp [walk, cellMv, h]
      · refine zero _ (hw3 7 0 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          fun i hi => ?_
        by_cases h : i % 2 = 0
        · simp [walk, cellMv, h]
        · by_cases h' : i + 1 ≤ T
          · simp [walk, cellMv, h, h', show (i + 1) % 2 = 0 by omega]
          · simp [walk, cellMv, h, h']
      · refine zero _ (hw3 6 1 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          fun i hi => ?_
        by_cases h : i % 2 = 0
        · by_cases h' : i = 0
          · simp [walk, cellMv, h']
          · simp [walk, cellMv, h, h', show ¬ (i - 1) % 2 = 0 by omega]
        · simp [walk, cellMv, h]
      · refine zero _ (hw3 7 1 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          fun i hi => ?_
        by_cases h : i % 2 = 0
        · simp [walk, cellMv, h]
        · have h' : i ≠ 0 := by omega
          simp [walk, cellMv, h, h', show (i - 1) % 2 = 0 by omega]
      · refine relE_of_sum ?_
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [matW_single, matW_single, matW_cons, matW_single, hpf 0 (by omega) (by omega),
          show (cellM M nq nm (q₀, w) T 4 : Matrix (Fin (T + 1)) (Fin (T + 1)) R) = laterM R T from if_pos rfl]
        exact later_eq fun i => if_pos rfl
      · refine relE_of_sum ?_
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [matW_single, matW_single, matW_cons, matW_single, hpf 1 (by omega) (by omega),
          show (cellM M nq nm (q₀, w) T 5 : Matrix (Fin (T + 1)) (Fin (T + 1)) R) = earlierM R T from
            (if_neg (by omega)).trans (if_pos rfl)]
        exact earlier_eq fun i => (if_neg (by omega)).trans (if_pos rfl)
    · -- the equations of the machine
      obtain ⟨q, _, he⟩ := List.mem_flatMap.1 he
      split_ifs at he with hq
      · cases he
      have hstate : ∀ i ≤ T, (M.run (q₀, w) i).1 = q → i + 1 ≤ T := by
        intro i hi h1
        by_contra h2
        have h3 : i = T := by omega
        exact hq (h1.symm.trans (h3 ▸ hT))
      rcases List.mem_cons.1 he with rfl | he
      · refine zero _ (fun s hs => ?_) fun i hi => ?_
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · exact hS _
          · omega
        · show (cellMv M nq nm (q₀, w) T (stateN (nq q)) i).bind _ = none
          rw [cellMv_state]
          by_cases h1 : nq (M.run (q₀, w) i).1 = nq q
          · have h2 := hstate i hi (hnq h1)
            rw [if_pos h1, Option.bind_some]
            simp [walk, cellMv, show i ≠ T by omega]
          · rw [if_neg h1]
            rfl
      · obtain ⟨a, _, he⟩ := List.mem_flatMap.1 he
        -- the front `t q`, `s a` of a word
        have front : ∀ v i, i ≤ T → walk (cellMv M nq nm (q₀, w) T) (stateN (nq q) :: letterN (nm a) :: v) i =
            if (M.run (q₀, w) i).1 = q ∧ (M.run (q₀, w) i).2.head? = some a then
              walk (cellMv M nq nm (q₀, w) T) v i else none := by
          intro v i hi
          show (cellMv M nq nm (q₀, w) T (stateN (nq q)) i).bind _ = _
          rw [cellMv_state]
          by_cases h1 : (M.run (q₀, w) i).1 = q
          · rw [if_pos (congrArg nq h1), Option.bind_some]
            show (cellMv M nq nm (q₀, w) T (letterN (nm a)) i).bind _ = _
            rw [cellMv_letter]
            by_cases h2 : (M.run (q₀, w) i).2.head? = some a
            · rw [if_pos (by rw [h2]; rfl), if_pos ⟨h1, h2⟩]
              rfl
            · rw [if_neg fun h3 => h2 ?_, if_neg fun h3 => h2 h3.2]
              · rfl
              · cases h4 : (M.run (q₀, w) i).2.head? with
                | none =>
                  rw [h4] at h3
                  cases h3
                | some b =>
                  rw [h4] at h3
                  exact congrArg some (hnm (Option.some.inj h3))
          · rw [if_neg fun h2 => h1 (hnq h2), if_neg fun h2 => h1 h2.1]
            rfl
        -- the next configuration
        have next : ∀ i, (M.run (q₀, w) i).1 = q → (M.run (q₀, w) i).2.head? = some a →
            ∃ v, (M.run (q₀, w) i).2 = a :: v ∧
              M.run (q₀, w) (i + 1) = (M.next q a, v ++ M.out q a) := by
          intro i h1 h2
          rw [QueueMachine.run_succ]
          generalize M.run (q₀, w) i = c at h1 h2
          obtain ⟨q', v⟩ := c
          cases v with
          | nil => cases h2
          | cons b v =>
            have h3 : q' = q := h1
            have h4 : b = a := Option.some.inj h2
            subst h3 h4
            exact ⟨v, rfl, rfl⟩
        have hstep : ∀ i, i + 1 ≤ T → cellMv M nq nm (q₀, w) T 0 i = some (i + 1) := by
          intro i hi
          rw [cellMv, if_pos rfl, if_pos hi]
        have hsmall : ∀ v : List ℕ, (∀ s ∈ v, s ≠ 4 ∧ s ≠ 5) →
            ∀ s ∈ stateN (nq q) :: letterN (nm a) :: v, s ≠ 4 ∧ s ≠ 5 := by
          intro v hv s hs
          rcases List.mem_cons.1 hs with rfl | hs
          · exact hS _
          · rcases List.mem_cons.1 hs with rfl | hs
            · exact hA _
            · exact hv s hs
        rcases List.mem_cons.1 he with rfl | he
        · refine good _ _ (hsmall _ fun s hs => ?_) (hsmall _ fun s hs => ?_) fun i hi => ?_
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl
            · omega
            · exact hS _
          · rw [List.mem_singleton.1 hs]
            omega
          · rw [front _ i hi, front _ i hi]
            by_cases h1 : (M.run (q₀, w) i).1 = q ∧ (M.run (q₀, w) i).2.head? = some a
            · rw [if_pos h1, if_pos h1]
              have h2 := hstate i hi h1.1
              obtain ⟨v, _, h3⟩ := next i h1.1 h1.2
              show (cellMv M nq nm (q₀, w) T 0 i).bind _ = (cellMv M nq nm (q₀, w) T 0 i).bind _
              rw [hstep i h2, Option.bind_some, Option.bind_some]
              show (cellMv M nq nm (q₀, w) T (stateN (nq (M.next q a))) (i + 1)).bind some = some (i + 1)
              rw [cellMv_state, h3, if_pos rfl]
              rfl
            · rw [if_neg h1, if_neg h1]
        · have he8 : ∀ i, i ≤ T → (M.run (q₀, w) i).1 = q → (M.run (q₀, w) i).2.head? = some a →
              cellMv M nq nm (q₀, w) T 8 i =
                if i + (M.run (q₀, w) i).2.length ≤ T then some (i + (M.run (q₀, w) i).2.length)
                  else none := fun i _ _ _ => cellMv_eight M nq nm i
          rcases List.mem_cons.1 he with rfl | he
          · refine good _ _ (hsmall _ fun s hs => ?_) (hsmall _ fun s hs => ?_) fun i hi => ?_
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl <;> omega
            · rcases List.mem_cons.1 hs with rfl | hs
              · omega
              · exact hrep _ s hs
            · show walk _ (stateN (nq q) :: letterN (nm a) :: [0, 8]) i =
                walk _ (stateN (nq q) :: letterN (nm a) :: (8 :: List.replicate (M.out q a).length 0)) i
              rw [front _ i hi, front _ i hi]
              by_cases h1 : (M.run (q₀, w) i).1 = q ∧ (M.run (q₀, w) i).2.head? = some a
              · rw [if_pos h1, if_pos h1]
                have h2 := hstate i hi h1.1
                obtain ⟨v, h3, h4⟩ := next i h1.1 h1.2
                show (cellMv M nq nm (q₀, w) T 0 i).bind _ = (cellMv M nq nm (q₀, w) T 8 i).bind _
                rw [hstep i h2, Option.bind_some, he8 i hi h1.1 h1.2, h3]
                show (cellMv M nq nm (q₀, w) T 8 (i + 1)).bind some = _
                rw [cellMv_eight, h4]
                have e1 : i + 1 + (v ++ M.out q a).length = i + (a :: v).length + (M.out q a).length := by
                  rw [List.length_append, List.length_cons]
                  omega
                by_cases h5 : i + (a :: v).length ≤ T
                · rw [if_pos h5, Option.bind_some, walk_replicate M nq nm _ _ h5, e1]
                  split_ifs <;> rfl
                · rw [if_neg h5, if_neg (by rw [e1]; omega)]
                  rfl
              · rw [if_neg h1, if_neg h1]
          · refine write [stateN (nq q), letterN (nm a), 8] _ (hsmall _ fun s hs => ?_) (fun i hi j hj => ?_) e he
            · rw [List.mem_singleton.1 hs]
              omega
            · rw [front _ i hi] at hj
              by_cases h1 : (M.run (q₀, w) i).1 = q ∧ (M.run (q₀, w) i).2.head? = some a
              · rw [if_pos h1] at hj
                have hj' : (cellMv M nq nm (q₀, w) T 8 i).bind some = some j := hj
                rw [he8 i hi h1.1 h1.2] at hj'
                obtain ⟨v, h3, h4⟩ := next i h1.1 h1.2
                by_cases h5 : i + (M.run (q₀, w) i).2.length ≤ T
                · rw [if_pos h5] at hj'
                  have h6 : i + (M.run (q₀, w) i).2.length = j := Option.some.inj hj'
                  refine ⟨h6 ▸ h5, fun r k hk hr => ?_⟩
                  rw [List.getElem?_map] at hk
                  cases h7 : (M.out q a)[r]? with
                  | none =>
                    rw [h7] at hk
                    cases hk
                  | some b =>
                    rw [h7] at hk
                    have h8 : (M.run (q₀, w) (i + 1)).2[v.length + r]? = some b := by
                      rw [h4]
                      show (v ++ M.out q a)[v.length + r]? = some b
                      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, h7]
                    have h9 := head_later h8
                    have e1 : i + 1 + (v.length + r) = j + r := by
                      rw [← h6, h3, List.length_cons]
                      omega
                    rw [e1] at h9
                    rw [h9]
                    exact hk
                · rw [if_neg h5] at hj'
                  cases hj'
              · rw [if_neg h1] at hj
                cases hj
  · -- the equations of the start
    have h2 : ∀ i, cellMv M nq nm (q₀, w) T 2 i = if i = 0 then some 0 else none := fun i => by
      rw [cellMv, if_neg (by omega), if_neg (by omega), if_pos rfl]
    rcases List.mem_cons.1 he with rfl | he
    · refine good _ _ (fun s hs => ?_) (fun s hs => ?_) fun i hi => ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · omega
        · exact hS _
      · rw [List.mem_singleton.1 hs]
        omega
      · show (cellMv M nq nm (q₀, w) T 2 i).bind _ = (cellMv M nq nm (q₀, w) T 2 i).bind _
        rw [h2]
        by_cases h1 : i = 0
        · rw [if_pos h1, Option.bind_some, Option.bind_some]
          show (cellMv M nq nm (q₀, w) T (stateN (nq q₀)) 0).bind some = some 0
          rw [cellMv_state, if_pos (show nq (M.run (q₀, w) 0).1 = nq q₀ from rfl)]
          rfl
        · rw [if_neg h1]
          rfl
    · rcases List.mem_cons.1 he with rfl | he
      · refine good _ _ (fun s hs => ?_) (fun s hs => ?_) fun i hi => ?_
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl <;> omega
        · rcases List.mem_cons.1 hs with rfl | hs
          · omega
          · exact hrep _ s hs
        · show (cellMv M nq nm (q₀, w) T 2 i).bind _ = (cellMv M nq nm (q₀, w) T 2 i).bind
            (walk (cellMv M nq nm (q₀, w) T) (List.replicate (w.map nm).length 0))
          rw [h2]
          by_cases h1 : i = 0
          · rw [if_pos h1, Option.bind_some, Option.bind_some]
            show (cellMv M nq nm (q₀, w) T 8 0).bind some = _
            rw [cellMv_eight, walk_replicate M nq nm _ 0 (Nat.zero_le _), List.length_map]
            show (if 0 + w.length ≤ T then some (0 + w.length) else none).bind some = _
            split_ifs <;> rfl
          · rw [if_neg h1]
            rfl
      · refine write [2] _ (fun s hs => ?_) (fun i hi j hj => ?_) e he
        · rw [List.mem_singleton.1 hs]
          omega
        · have hj' : (cellMv M nq nm (q₀, w) T 2 i).bind some = some j := hj
          rw [h2] at hj'
          by_cases h1 : i = 0
          · rw [if_pos h1] at hj'
            have h3 : 0 = j := Option.some.inj hj'
            subst h3
            refine ⟨Nat.zero_le _, fun r k hk _ => ?_⟩
            rw [List.getElem?_map] at hk
            cases h7 : w[r]? with
            | none =>
              rw [h7] at hk
              cases hk
            | some b =>
              rw [h7] at hk
              have h8 : (M.run (q₀, w) 0).2[r]? = some b := h7
              rw [head_later h8]
              exact hk
          · rw [if_neg h1] at hj'
            cases hj'

/-- The entries of the matrices are zero or one. -/
theorem cellM_le_one {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CanonicallyOrderedAdd R] (c : Q × List A) (T s : ℕ) (i j : Fin (T + 1)) :
    (cellM M nq nm c T s : Matrix (Fin (T + 1)) (Fin (T + 1)) R) i j ≤ 1 := by
  have h : ∀ p : Prop, ∀ [Decidable p], (if p then (1 : R) else 0) ≤ 1 := by
    intro p _
    split_ifs
    · exact le_rfl
    · exact zero_le _
  unfold cellM
  split_ifs
  · exact h _
  · exact h _
  · exact h _

end Solution

end ObservationBoundary.Meta.MatrixTermination
