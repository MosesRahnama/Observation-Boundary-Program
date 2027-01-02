/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelGrowth
import ObservationBoundary.Meta.MatrixTermination.FixedDimensionReduction

set_option autoImplicit false

/-!
# A family of string rewriting systems

For two polynomials `P` and `Q` with natural coefficients and a number `D` this module defines the string rewriting system
`sys D (P, Q)`. A part of it, the system `stS D`, depends on `D` alone.

An automaton that is compatible with `sys D (P, Q)` and strict for one rule has at least `D + 2` states (module
`LevelStates`). With `D + 2` states its weights contain a solution of `P = Q` (module `LevelSolutions`). A solution gives an
automaton with `D + 2` states that is strict for all rules, and an automaton with `D + 3` states always exists (module
`LevelModels`).

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

open Matrix

/-! ## The letters -/

/-- The letters `o`, `g`, `k`, `b` and `e` have the numbers `0`, `1`, `2`, `3` and `4`. The letter `a_j` has the number
`5 + 2 * j`. -/
def aS (j : ℕ) : ℕ := 5 + 2 * j

/-- The letter `v_j` has the number `6 + 2 * j`. -/
def vS (j : ℕ) : ℕ := 6 + 2 * j

/-- The letter `m_x` of an unknown `x`. -/
def mL (D x : ℕ) : ℕ := 5 + 2 * D + 2 * x

/-- The letter `u_w` of a word `w` of unknowns. -/
def uL (D : ℕ) (w : List ℕ) : ℕ := 6 + 2 * D + 2 * Encodable.encode w

/-! ## The rules for the number of states -/

/-- The word `a_j v_j ^ (D + 1)`. -/
def pump (D j : ℕ) : List ℕ := aS j :: List.replicate (D + 1) (vS j)

/-- The words `pump D j` for all `j < D`, one after another. -/
def pumps (D : ℕ) : List ℕ := (List.range D).flatMap (pump D)

/-- The word `o k o o` and the words `pump D h` for all `h < D` with `h ≠ j`. -/
def fence (D j : ℕ) : List ℕ := 0 :: 2 :: 0 :: 0 :: ((List.range D).filter (· ≠ j)).flatMap (pump D)

/-- The number of letters `o` in the bound for the words `pumps D`. -/
def budget (D : ℕ) : ℕ := (D + 1) * 2 ^ (D + 3)

/-- The four rules of the gadget `j`. -/
def gadS (D j : ℕ) : List (List ℕ × List ℕ) :=
  [([aS j], []), ([vS j], []), ([aS j, vS j], [0, vS j, aS j, aS j]), (0 :: fence D j, fence D j ++ [vS j, vS j])]

/-- The system for the number of states, with `4 * D + 4` rules. -/
def stS (D : ℕ) : List (List ℕ × List ℕ) :=
  ([0], []) :: ([0, 1], [1, 0, 0]) :: ([0, 0, 2], [2, 0]) ::
    (2 :: List.replicate (budget D) 0, 2 :: (pumps D ++ [2])) :: (List.range D).flatMap (gadS D)

/-! ## The words of two polynomials -/

/-- The nonempty ends of a word. -/
def sfx : List ℕ → List (List ℕ)
  | [] => []
  | x :: w => (x :: w) :: sfx w

/-- The words of a list, each of them once. -/
def once (l : List (List ℕ)) : List (List ℕ) := l.foldr (fun w acc => if w ∈ acc then acc else w :: acc) []

/-- The words with letters: the empty word, the unknowns and the nonempty ends of the monomials, each of them once. -/
def words (p : List (List ℕ) × List (List ℕ)) : List (List ℕ) :=
  [] :: once ((p.1 ++ p.2).flatMap fun w => sfx w ++ w.map fun x => [x])

/-! ## The rules for an equation -/

/-- The word `b k e k y₁ k ... yₜ k`. -/
def br (ys : List ℕ) : List ℕ := 3 :: 2 :: 4 :: 2 :: ys.flatMap fun y => [y, 2]

/-- The pairs of words for the letter of the first unknown `x` of a word `x :: w`, and for the product of `x` and `w`. -/
def wordP (D : ℕ) : List ℕ → List (List ℕ × List ℕ)
  | [] => []
  | x :: w => [(br [mL D x], br [uL D [x]]), (br [uL D w, mL D x], br [uL D [x], uL D w, uL D (x :: w)])]

/-- The pairs of words. The two rules of a pair state equal rows at one state. -/
def pairsS (D : ℕ) (p : List (List ℕ) × List (List ℕ)) : List (List ℕ × List ℕ) :=
  ([3, 2, 1, 2], [3, 2, 0, 2, 0, 2]) :: (br [uL D []], br [0]) :: (br (p.1.map (uL D)), br (p.2.map (uL D))) ::
    (words p).flatMap fun w => (br [uL D w, 0], br [0, uL D w]) :: wordP D w

/-- The two rules of a pair of words. -/
def pairR (r : List ℕ × List ℕ) : List (List ℕ × List ℕ) := [(0 :: r.1, r.2), (0 :: r.2, r.1)]

/-- The rule for the letter of the first unknown of a word. -/
def shiftR (D : ℕ) : List ℕ → List (List ℕ × List ℕ)
  | [] => []
  | x :: _ => [([0, 0, mL D x, 2], [mL D x, 2, 0])]

/-- The system for the number `D` and two polynomials. -/
def sys (D : ℕ) (p : List (List ℕ) × List (List ℕ)) : List (List ℕ × List ℕ) :=
  stS D ++ (([0, 2, 2], [2]) :: ((words p).flatMap (shiftR D) ++ (pairsS D p).flatMap pairR))

/-! ## The rules of the lists -/

section Members

variable {D : ℕ} {p : List (List ℕ) × List (List ℕ)}

theorem mem_stS_gad {j : ℕ} (hj : j < D) {ρ : List ℕ × List ℕ} (h : ρ ∈ gadS D j) : ρ ∈ stS D :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, h⟩))))

theorem stS_subset : stS D ⊆ sys D p := List.subset_append_left _ _

theorem mem_sys_idem : (([0, 2, 2], [2]) : List ℕ × List ℕ) ∈ sys D p :=
  List.mem_append_right _ List.mem_cons_self

theorem mem_sys_shift {x : ℕ} {w : List ℕ} (h : x :: w ∈ words p) : ([0, 0, mL D x, 2], [mL D x, 2, 0]) ∈ sys D p :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨_, h, List.mem_cons_self⟩)))

theorem mem_sys_pair {r : List ℕ × List ℕ} (h : r ∈ pairsS D p) :
    ((0 :: r.1, r.2) : List ℕ × List ℕ) ∈ sys D p ∧ ((0 :: r.2, r.1) : List ℕ × List ℕ) ∈ sys D p :=
  ⟨List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨r, h, List.mem_cons_self⟩))),
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨r, h, List.mem_cons_of_mem _ List.mem_cons_self⟩)))⟩

/-- The rules of the system. -/
theorem sys_cases {ρ : List ℕ × List ℕ} (h : ρ ∈ sys D p) : ρ ∈ stS D ∨ ρ = ([0, 2, 2], [2]) ∨
    (∃ x w, x :: w ∈ words p ∧ ρ = ([0, 0, mL D x, 2], [mL D x, 2, 0])) ∨
      ∃ r ∈ pairsS D p, ρ = (0 :: r.1, r.2) ∨ ρ = (0 :: r.2, r.1) := by
  rcases List.mem_append.1 h with h | h
  · exact Or.inl h
  rcases List.mem_cons.1 h with h | h
  · exact Or.inr (Or.inl h)
  rcases List.mem_append.1 h with h | h
  · obtain ⟨w, hw, h⟩ := List.mem_flatMap.1 h
    cases w with
    | nil => exact absurd h List.not_mem_nil
    | cons x w => exact Or.inr (Or.inr (Or.inl ⟨x, w, hw, List.mem_singleton.1 h⟩))
  · obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 h
    refine Or.inr (Or.inr (Or.inr ⟨r, hr, ?_⟩))
    simpa [pairR] using h

theorem mem_pairs_first : (([3, 2, 1, 2], [3, 2, 0, 2, 0, 2]) : List ℕ × List ℕ) ∈ pairsS D p := List.mem_cons_self

theorem mem_pairs_unit : (br [uL D []], br [0]) ∈ pairsS D p := List.mem_cons_of_mem _ List.mem_cons_self

theorem mem_pairs_side : (br (p.1.map (uL D)), br (p.2.map (uL D))) ∈ pairsS D p :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem mem_pairs_comm {w : List ℕ} (h : w ∈ words p) : (br [uL D w, 0], br [0, uL D w]) ∈ pairsS D p :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.2 ⟨w, h, List.mem_cons_self⟩)))

theorem mem_pairs_word {w : List ℕ} (h : w ∈ words p) {r : List ℕ × List ℕ} (hr : r ∈ wordP D w) : r ∈ pairsS D p :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.2 ⟨w, h, List.mem_cons_of_mem _ hr⟩)))

/-- The pairs of words. -/
theorem pairs_cases {r : List ℕ × List ℕ} (h : r ∈ pairsS D p) :
    r = ([3, 2, 1, 2], [3, 2, 0, 2, 0, 2]) ∨ r = (br [uL D []], br [0]) ∨
      r = (br (p.1.map (uL D)), br (p.2.map (uL D))) ∨ (∃ w ∈ words p, r = (br [uL D w, 0], br [0, uL D w])) ∨
        ∃ x w, x :: w ∈ words p ∧ (r = (br [mL D x], br [uL D [x]]) ∨
          r = (br [uL D w, mL D x], br [uL D [x], uL D w, uL D (x :: w)])) := by
  rcases List.mem_cons.1 h with h | h
  · exact Or.inl h
  rcases List.mem_cons.1 h with h | h
  · exact Or.inr (Or.inl h)
  rcases List.mem_cons.1 h with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  obtain ⟨w, hw, h⟩ := List.mem_flatMap.1 h
  rcases List.mem_cons.1 h with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hw, h⟩)))
  · cases w with
    | nil => exact absurd h List.not_mem_nil
    | cons x w =>
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨x, w, hw, ?_⟩)))
      simpa [wordP] using h

/-- Both words of a pair start with the letters `b` and `k`. -/
theorem pairs_front {r : List ℕ × List ℕ} (h : r ∈ pairsS D p) : ∃ u v, r = (3 :: 2 :: u, 3 :: 2 :: v) := by
  rcases pairs_cases h with rfl | rfl | rfl | ⟨w, _, rfl⟩ | ⟨x, w, _, rfl | rfl⟩ <;> exact ⟨_, _, rfl⟩

end Members

/-! ## The words with letters -/

section Words

variable {p : List (List ℕ) × List (List ℕ)}

theorem mem_once {l : List (List ℕ)} : ∀ {w : List ℕ}, w ∈ once l ↔ w ∈ l := by
  induction l with
  | nil => exact Iff.rfl
  | cons v l ih =>
    intro w
    show w ∈ (if v ∈ once l then once l else v :: once l) ↔ _
    split_ifs with h
    · rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun e => e ▸ ih.1 h) id⟩
    · rw [List.mem_cons, List.mem_cons, ih]

theorem once_nodup (l : List (List ℕ)) : (once l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons v l ih =>
    show (if v ∈ once l then once l else v :: once l).Nodup
    split_ifs with h
    · exact ih
    · exact List.nodup_cons.2 ⟨h, ih⟩

theorem nil_notMem_sfx : ∀ w : List ℕ, [] ∉ sfx w
  | [] => List.not_mem_nil
  | x :: w => fun h => (List.mem_cons.1 h).elim (fun h => List.cons_ne_nil x w h.symm) (nil_notMem_sfx w)

/-- Each upper letter occurs once in the list of letters. -/
theorem words_nodup : (words p).Nodup := by
  refine List.nodup_cons.2 ⟨fun h => ?_, once_nodup _⟩
  obtain ⟨w, _, h⟩ := List.mem_flatMap.1 (mem_once.1 h)
  rcases List.mem_append.1 h with h | h
  · exact nil_notMem_sfx w h
  · obtain ⟨x, _, h⟩ := List.mem_map.1 h
    exact List.cons_ne_nil x [] h

theorem nil_mem_words : [] ∈ words p := List.mem_cons_self

theorem self_mem_sfx {w : List ℕ} (h : w ≠ []) : w ∈ sfx w := by
  cases w with
  | nil => exact absurd rfl h
  | cons x w => exact List.mem_cons_self

/-- The monomials are words with letters. -/
theorem mono_mem_words {w : List ℕ} (h : w ∈ p.1 ++ p.2) : w ∈ words p := by
  rcases eq_or_ne w [] with rfl | h0
  · exact nil_mem_words
  · exact List.mem_cons_of_mem _ (mem_once.2 (List.mem_flatMap.2 ⟨w, h, List.mem_append_left _ (self_mem_sfx h0)⟩))

theorem sfx_cons {x : ℕ} {w : List ℕ} : ∀ {v : List ℕ}, x :: w ∈ sfx v → x ∈ v ∧ (w = [] ∨ w ∈ sfx v)
  | [], h => absurd h List.not_mem_nil
  | y :: v, h => by
    rcases List.mem_cons.1 h with h | h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      refine ⟨List.mem_cons_self, ?_⟩
      rcases eq_or_ne w [] with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (List.mem_cons_of_mem _ (self_mem_sfx h0))
    · obtain ⟨h1, h2⟩ := sfx_cons h
      exact ⟨List.mem_cons_of_mem _ h1, h2.imp id (List.mem_cons_of_mem _)⟩

/-- The first letter and the rest of a word with a letter are words with letters. -/
theorem cons_mem_words {x : ℕ} {w : List ℕ} (h : x :: w ∈ words p) : [x] ∈ words p ∧ w ∈ words p := by
  rcases List.mem_cons.1 h with h | h
  · exact absurd h (List.cons_ne_nil _ _)
  obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 (mem_once.1 h)
  have key : ∀ u, u ∈ sfx v ++ v.map (fun x => [x]) → u ∈ words p := fun u hu =>
    List.mem_cons_of_mem _ (mem_once.2 (List.mem_flatMap.2 ⟨v, hv, hu⟩))
  rcases List.mem_append.1 h with h | h
  · obtain ⟨h1, h2⟩ := sfx_cons h
    refine ⟨key _ (List.mem_append_right _ (List.mem_map.2 ⟨x, h1, rfl⟩)), ?_⟩
    rcases h2 with rfl | h2
    · exact nil_mem_words
    · exact key _ (List.mem_append_left _ h2)
  · obtain ⟨y, hy, h⟩ := List.mem_map.1 h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact ⟨key _ (List.mem_append_right _ (List.mem_map.2 ⟨y, hy, rfl⟩)), nil_mem_words⟩

end Words

/-! ## Loops at the states of a word -/

section Loops

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
  {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) R}

theorem word_loop {z : Fin d} (hz : ∀ a, 1 ≤ A a z z) (w : List ℕ) : 1 ≤ matW A w z z := by
  induction w with
  | nil => rw [matW_nil, Matrix.one_apply_eq]
  | cons a w ih =>
    rw [matW_cons]
    exact (one_le_mul (hz a) ih).trans (mul_le_mul_entry (A a) (matW A w) z z z)

/-- The entry of a letter at two states with loops is at most the entry of a word with this letter. -/
theorem factor_le {z q : Fin d} (hz : ∀ a, 1 ≤ A a z z) (hq : ∀ a, 1 ≤ A a q q) {y : ℕ} {w : List ℕ} (hy : y ∈ w) :
    A y z q ≤ matW A w z q := by
  obtain ⟨u, v, h⟩ := List.append_of_mem hy
  rw [h, matW_append, matW_cons]
  calc A y z q ≤ A y z q * matW A v q q := le_mul_of_one_le_right' (word_loop hq v)
    _ ≤ (A y * matW A v) z q := mul_le_mul_entry _ _ z q q
    _ ≤ matW A u z z * (A y * matW A v) z q := le_mul_of_one_le_left' (word_loop hz u)
    _ ≤ _ := mul_le_mul_entry _ _ z z q

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
/-- The matrix of a power of a letter is the power of its matrix. -/
theorem matW_replicate {D : ℕ} (M : ℕ → Matrix (Fin D) (Fin D) R) (a n : ℕ) :
    matW M (List.replicate n a) = M a ^ n := by
  unfold matW
  rw [List.map_replicate, List.prod_replicate]

end Loops

end ObservationBoundary.Meta.MatrixTermination.Levels
