/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.RationalChain
import ObservationBoundary.Meta.MatrixTermination.StringFixedDimension

set_option autoImplicit false

/-!
# Finite string rewriting systems and polynomial equations over a field

For each dimension `d + 2` and each list of equations between products of unknowns the file gives a finite
string rewriting system. An interpretation of this dimension over the nonnegative numbers of a field that
orients the system gives a solution of the equations in positive numbers of the field. The interpretation may
use each set `J` of strict coordinates, and no monotonicity is demanded.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## The system -/

section System

/-- The assignment `μ` solves all equations. -/
def SolvesK {𝕂 : Type*} [CommSemiring 𝕂] (μ : ℕ → 𝕂) (E : Eqs) : Prop :=
  (∀ r ∈ E.1, μ r.1 = 1 + (r.2.map μ).prod) ∧ ∀ r ∈ E.2, (r.1.map μ).prod = (r.2.map μ).prod

/-- The word of the projection with the number `i`: one letter for `i ≤ d + 1`, the empty word for
`i = d + 2`. -/
def pl (d i : ℕ) : List ℕ := if i ≤ d + 1 then [10 + i] else []

/-- The letter of an unknown. -/
def xl (d k : ℕ) : ℕ := d + 12 + 2 * k

/-- The second letter of an unknown. Its matrix carries the ratio of the matrix of the first letter. -/
def yl (d k : ℕ) : ℕ := d + 13 + 2 * k

/-- Two rules for an equation between two words. The letter `e` has the number `1`. -/
def eqE (u v : List ℕ) : List (List ℕ × List ℕ) := [(u ++ [1], v), (v ++ [1], u)]

/-- The letters of the core: `u`, `l`, `d`, and two letters for each unknown. -/
def coreL (d : ℕ) (E : Eqs) : List ℕ := [6, 7, 8] ++ (vars E).flatMap fun k => [xl d k, yl d k]

/-- The equations of the chain of projections. -/
def pairsP (d : ℕ) : List (List ℕ × List ℕ) := (List.range d).flatMap fun i =>
  [(pl d (i + 2) ++ pl d (i + 2), pl d (i + 2)), (pl d (i + 2) ++ pl d (i + 3), pl d (i + 2)),
    (pl d (i + 3) ++ pl d (i + 2), pl d (i + 2))]

/-- The equations that place a letter of the core below the last projection. -/
def pairsS (d : ℕ) (E : Eqs) : List (List ℕ × List ℕ) :=
  (coreL d E).flatMap fun z => [(z :: pl d 2, [z]), (pl d 2 ++ [z], [z])]

/-- The equations of the three letters `u`, `l` and `d`. -/
def pairsD : List (List ℕ × List ℕ) := [([8, 6], [6, 6, 8]), ([7, 8], [8, 7, 7])]

/-- The equations of the two letters of an unknown. -/
def pairsX (d : ℕ) (E : Eqs) : List (List ℕ × List ℕ) :=
  (vars E).map fun k => ([xl d k, 6], [yl d k, xl d k])

/-- The equations of the list `E`: one for a sum `y = 1 + w`, two for an equation between products. -/
def pairsE (d : ℕ) (E : Eqs) : List (List ℕ × List ℕ) :=
  (E.1.map fun r => (yl d r.1 :: r.2.map (xl d), 6 :: (r.2.map (xl d) ++ [6]))) ++
    E.2.flatMap fun r => [(r.1.map (xl d) ++ r.2.map (xl d), r.2.map (xl d) ++ r.1.map (xl d)),
      (r.1.map (xl d) ++ 6 :: r.2.map (xl d), r.2.map (xl d) ++ 6 :: r.1.map (xl d))]

/-- All equations between words. -/
def wordEqs (d : ℕ) (E : Eqs) : List (List ℕ × List ℕ) :=
  pairsP d ++ (pairsS d E ++ (pairsD ++ (pairsX d E ++ pairsE d E)))

/-- The rules with a fixed number of letters. The letters `q`, `c`, `a` have the numbers `0`, `2`, `3`. -/
def baseR (d : ℕ) : List (List ℕ × List ℕ) :=
  [([0], []), ([0], [1]), ([1], []), ([2], []), ([3], []),
    (rep [0] (d + 2) ++ [2], 2 :: (rep [0] (d + 2) ++ [1])), ([6, 7, 3], [3, 3, 6, 7])]

/-- The rule that separates two neighbours of the chain. The letters `s` and `t` have the numbers `4` and
`5`. -/
def sepR (d i : ℕ) : List ℕ × List ℕ := (4 :: (rep (pl d (i + 3)) (d + 2) ++ [5]),
  4 :: (rep (pl d (i + 3)) (d + 2) ++ (pl d (i + 2) ++ (rep (pl d (i + 3)) (d + 2) ++ [5]))))

/-- The string rewriting system of a list of equations for the dimension `d + 2`. -/
def ratSys (d : ℕ) (E : Eqs) : List (List ℕ × List ℕ) :=
  baseR d ++ ((coreL d E).flatMap (fun z => [([0], [z]), ([z, 1], pl d 2)]) ++
    ((List.range d).map (fun i => ([0], pl d (i + 2))) ++
    ((List.range d).map (sepR d) ++ (wordEqs d E).flatMap fun r => eqE r.1 r.2)))

variable {d : ℕ} {E : Eqs}

theorem mem_baseR {ρ : List ℕ × List ℕ} (h : ρ ∈ baseR d) : ρ ∈ ratSys d E := List.mem_append_left _ h

theorem mem_coreR {z : ℕ} (h : z ∈ coreL d E) {ρ : List ℕ × List ℕ}
    (hρ : ρ ∈ [([0], [z]), ([z, 1], pl d 2)]) : ρ ∈ ratSys d E :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨z, h, hρ⟩))

theorem mem_projR {i : ℕ} (h : i < d) : (([0], pl d (i + 2)) : List ℕ × List ℕ) ∈ ratSys d E :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.2 ⟨i, List.mem_range.2 h, rfl⟩)))

theorem mem_sepR {i : ℕ} (h : i < d) : sepR d i ∈ ratSys d E :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.2 ⟨i, List.mem_range.2 h, rfl⟩))))

theorem mem_eqE {u v : List ℕ} (h : (u, v) ∈ wordEqs d E) {ρ : List ℕ × List ℕ} (hρ : ρ ∈ eqE u v) :
    ρ ∈ ratSys d E :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨(u, v), h, hρ⟩))))

theorem mem_pairsP {i : ℕ} (h : i < d) {ρ : List ℕ × List ℕ}
    (hρ : ρ ∈ [(pl d (i + 2) ++ pl d (i + 2), pl d (i + 2)), (pl d (i + 2) ++ pl d (i + 3), pl d (i + 2)),
      (pl d (i + 3) ++ pl d (i + 2), pl d (i + 2))]) : ρ ∈ wordEqs d E :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 h, hρ⟩)

theorem mem_pairsS {z : ℕ} (h : z ∈ coreL d E) {ρ : List ℕ × List ℕ}
    (hρ : ρ ∈ [(z :: pl d 2, [z]), (pl d 2 ++ [z], [z])]) : ρ ∈ wordEqs d E :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨z, h, hρ⟩))

theorem mem_pairsD {ρ : List ℕ × List ℕ} (hρ : ρ ∈ pairsD) : ρ ∈ wordEqs d E :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hρ))

theorem mem_pairsX {k : ℕ} (h : k ∈ vars E) :
    (([xl d k, 6], [yl d k, xl d k]) : List ℕ × List ℕ) ∈ wordEqs d E :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.2 ⟨k, h, rfl⟩))))

theorem mem_pairsE {ρ : List ℕ × List ℕ} (hρ : ρ ∈ pairsE d E) : ρ ∈ wordEqs d E :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hρ)))

theorem core_three {z : ℕ} (h : z = 6 ∨ z = 7 ∨ z = 8) : z ∈ coreL d E :=
  List.mem_append_left _ (by simpa using h)

theorem core_xl {k : ℕ} (h : k ∈ vars E) : xl d k ∈ coreL d E :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨k, h, List.mem_cons_self⟩)

theorem core_yl {k : ℕ} (h : k ∈ vars E) : yl d k ∈ coreL d E :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨k, h, List.mem_cons_of_mem _ List.mem_cons_self⟩)

theorem vars_plus {r : ℕ × List ℕ} (hr : r ∈ E.1) : r.1 ∈ vars E ∧ ∀ k ∈ r.2, k ∈ vars E :=
  ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩), fun _ hk =>
    List.mem_append_left _ (List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ hk⟩)⟩

theorem vars_mono {r : List ℕ × List ℕ} (hr : r ∈ E.2) : (∀ k ∈ r.1, k ∈ vars E) ∧ ∀ k ∈ r.2, k ∈ vars E :=
  ⟨fun _ hk => List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, List.mem_append_left _ hk⟩), fun _ hk =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, List.mem_append_right _ hk⟩)⟩

theorem core_words {w : List ℕ} (h : ∀ k ∈ w, k ∈ vars E) : ∀ a ∈ w.map (xl d), a ∈ coreL d E := fun a ha => by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
  exact core_xl (h k hk)

end System

/-! ## From an interpretation to a solution -/

section Extract

variable {𝕂 : Type*} [Semifield 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂]
  {d : ℕ} {E : Eqs}

/-- Matrices with at most two rows for the core letters, with diagonal entries of at least one, solve the
equations. The value of an unknown is the ratio of the two diagonal entries of its first letter. -/
theorem solves_of_corner {n : ℕ} (hn : n ≤ 2) {ρ : ℕ → Matrix (Fin n) (Fin n) 𝕂}
    (ge : ∀ z ∈ coreL d E, ∀ i, 1 ≤ ρ z i i)
    (e3 : ρ 8 * ρ 6 = ρ 6 * (ρ 6 * ρ 8)) (e4 : ρ 7 * ρ 8 = ρ 8 * (ρ 7 * ρ 7))
    {y : Fin n → 𝕂} (hy : y ≠ 0) (hg : ∀ i, 2 * y i ≤ ((ρ 6 * ρ 7) *ᵥ y) i)
    (hx : ∀ k ∈ vars E, ρ (xl d k) * ρ 6 = ρ (yl d k) * ρ (xl d k))
    (hp : ∀ r ∈ E.1, ρ (yl d r.1) * matW ρ (r.2.map (xl d)) = ρ 6 * (matW ρ (r.2.map (xl d)) * ρ 6))
    (hm : ∀ r ∈ E.2, matW ρ (r.1.map (xl d)) * matW ρ (r.2.map (xl d)) =
        matW ρ (r.2.map (xl d)) * matW ρ (r.1.map (xl d)) ∧
      matW ρ (r.1.map (xl d)) * (ρ 6 * matW ρ (r.2.map (xl d))) =
        matW ρ (r.2.map (xl d)) * (ρ 6 * matW ρ (r.1.map (xl d)))) :
    ∃ μ : ℕ → 𝕂, (∀ k, 0 < μ k) ∧ SolvesK μ E := by
  classical
  have g6 := ge 6 (core_three (Or.inl rfl))
  have g7 := ge 7 (core_three (Or.inr (Or.inl rfl)))
  have g8 := ge 8 (core_three (Or.inr (Or.inr rfl)))
  have t6 : (ρ 8 * ρ 6).trace = (ρ 8 * ρ 6 * ρ 6).trace := by
    calc (ρ 8 * ρ 6).trace = (ρ 6 * ρ 6 * ρ 8).trace := by rw [e3, mul_assoc]
      _ = (ρ 8 * ρ 6 * ρ 6).trace := by rw [Matrix.trace_mul_comm, mul_assoc]
  have t7 : (ρ 8 * ρ 7).trace = (ρ 8 * ρ 7 * ρ 7).trace := by
    calc (ρ 8 * ρ 7).trace = (ρ 7 * ρ 8).trace := Matrix.trace_mul_comm _ _
      _ = (ρ 8 * ρ 7 * ρ 7).trace := by rw [e4, mul_assoc]
  have u6 := unip_facts g8 g6 t6
  obtain ⟨i, j, hij, all, hji, hpos⟩ := plane_unipotent hn u6 (unip_facts g8 g7 t7) hy hg
  have mul2 : ∀ (A B : Matrix (Fin n) (Fin n) 𝕂) (a b : Fin n), (A * B) a b = A a i * B i b + A a j * B j b :=
    fun A B a b => by rw [Matrix.mul_apply, sum_two hij all]
  have pos : ∀ z ∈ coreL d E, ∀ a, 0 < ρ z a a := fun z hz a => lt_of_lt_of_le one_pos (ge z hz a)
  have conj : ∀ k ∈ vars E, ρ (xl d k) j i = 0 ∧ (∀ a, ρ (yl d k) a a = 1) ∧
      ρ 6 i j * ρ (xl d k) i i = ρ (yl d k) i j * ρ (xl d k) j j := fun k hk =>
    plane_conj hij all u6.1 hji hpos (ge _ (core_xl hk)) (ge _ (core_yl hk)) (hx k hk)
  let μ : ℕ → 𝕂 := fun k => if k ∈ vars E then ρ (xl d k) i i / ρ (xl d k) j j else 1
  have hμ : ∀ k ∈ vars E, μ k = ρ (xl d k) i i / ρ (xl d k) j j := fun k hk => if_pos hk
  have ratio : ∀ k ∈ vars E, ρ (xl d k) i i = μ k * ρ (xl d k) j j := fun k hk => by
    rw [hμ k hk, div_mul_cancel₀ _ (pos _ (core_xl hk) j).ne']
  -- the words of unknowns
  have words : ∀ w : List ℕ, (∀ k ∈ w, k ∈ vars E) → matW ρ (w.map (xl d)) j i = 0 ∧
      0 < matW ρ (w.map (xl d)) j j ∧ matW ρ (w.map (xl d)) i i = (w.map μ).prod * matW ρ (w.map (xl d)) j j := by
    intro w
    induction w with
    | nil =>
      intro _
      show (1 : Matrix (Fin n) (Fin n) 𝕂) j i = 0 ∧ 0 < (1 : Matrix (Fin n) (Fin n) 𝕂) j j ∧
        (1 : Matrix (Fin n) (Fin n) 𝕂) i i = 1 * (1 : Matrix (Fin n) (Fin n) 𝕂) j j
      rw [Matrix.one_apply_ne hij.symm, Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one]
      exact ⟨rfl, one_pos, rfl⟩
    | cons k w ih =>
      intro hw
      have hk := hw k List.mem_cons_self
      obtain ⟨i1, i2, i3⟩ := ih fun a ha => hw a (List.mem_cons_of_mem _ ha)
      have z1 := (conj k hk).1
      rw [List.map_cons, matW_cons, List.map_cons, List.prod_cons, mul2, mul2, mul2, i1, z1, zero_mul, mul_zero,
        zero_mul, mul_zero, add_zero, zero_add, add_zero]
      refine ⟨rfl, mul_pos (pos _ (core_xl hk) j) i2, ?_⟩
      rw [ratio k hk, i3]
      ring
  refine ⟨μ, fun k => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · by_cases hk : k ∈ vars E
    · rw [hμ k hk]
      exact div_pos (pos _ (core_xl hk) i) (pos _ (core_xl hk) j)
    · show 0 < if k ∈ vars E then _ else (1 : 𝕂)
      rw [if_neg hk]
      exact one_pos
  · -- a sum
    obtain ⟨hy1, hw⟩ := vars_plus hr
    obtain ⟨i1, i2, i3⟩ := words r.2 hw
    obtain ⟨_, y1, y2⟩ := conj r.1 hy1
    obtain ⟨W, hW⟩ : ∃ W, W = matW ρ (r.2.map (xl d)) := ⟨_, rfl⟩
    have h1 := congrFun (congrFun (hp r hr) i) j
    rw [← hW] at i1 i2 i3 h1
    rw [mul2, mul2, mul2, mul2, y1, u6.1, u6.1, i1, one_mul, one_mul, zero_mul, zero_add, mul_one, mul_one] at h1
    have h2 : ρ (yl d r.1) i j * W j j = W i i * ρ 6 i j + ρ 6 i j * W j j := by
      refine add_left_cancel (a := W i j) (h1.trans ?_)
      ring
    have h3 : ρ (yl d r.1) i j = ρ 6 i j * (1 + (r.2.map μ).prod) := by
      refine mul_right_cancel₀ i2.ne' (h2.trans ?_)
      rw [i3]
      ring
    have h4 : ρ (xl d r.1) i i = (1 + (r.2.map μ).prod) * ρ (xl d r.1) j j := by
      refine mul_left_cancel₀ hpos.ne' (y2.trans ?_)
      rw [h3]
      ring
    rw [hμ r.1 hy1, h4, mul_div_assoc, div_self (pos _ (core_xl hy1) j).ne', mul_one]
  · -- an equation between products
    obtain ⟨hw1, hw2⟩ := vars_mono hr
    obtain ⟨_, a2, a3⟩ := words r.1 hw1
    obtain ⟨_, b2, b3⟩ := words r.2 hw2
    obtain ⟨c1, c2⟩ := hm r hr
    obtain ⟨V, hV⟩ : ∃ V, V = matW ρ (r.1.map (xl d)) := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W, W = matW ρ (r.2.map (xl d)) := ⟨_, rfl⟩
    rw [← hV] at a2 a3 c1 c2
    rw [← hW] at b2 b3 c1 c2
    have h1 := congrFun (congrFun c1 i) j
    have h2 := congrFun (congrFun c2 i) j
    rw [mul2, mul2] at h1
    rw [mul2 V, mul2 W, mul2, mul2, mul2, mul2, u6.1, u6.1, hji, one_mul, one_mul, one_mul, one_mul, zero_mul,
      zero_mul, zero_add, zero_add] at h2
    have h3 : V i i * W j j = W i i * V j j := by
      refine mul_left_cancel₀ hpos.ne' (add_left_cancel (a := V i i * W i j + V i j * W j j) ?_)
      calc V i i * W i j + V i j * W j j + ρ 6 i j * (V i i * W j j)
          = V i i * (W i j + ρ 6 i j * W j j) + V i j * W j j := by ring
        _ = W i i * (V i j + ρ 6 i j * V j j) + W i j * V j j := h2
        _ = W i i * V i j + W i j * V j j + ρ 6 i j * (W i i * V j j) := by ring
        _ = V i i * W i j + V i j * W j j + ρ 6 i j * (W i i * V j j) := by rw [h1]
    rw [a3, b3] at h3
    refine mul_right_cancel₀ (mul_pos a2 b2).ne' ?_
    calc (r.1.map μ).prod * (V j j * W j j) = (r.1.map μ).prod * V j j * W j j := by ring
      _ = (r.2.map μ).prod * W j j * V j j := h3
      _ = (r.2.map μ).prod * (V j j * W j j) := by ring

/-- An interpretation of dimension `d + 2` over the nonnegative numbers of a field that orients the
system of a list of equations gives a solution of the equations in positive numbers of the field. -/
theorem solves_of_rational [Archimedean 𝕂] (φ : 𝕂 →+* ℝ) {J : Set (Fin (d + 2))} {δ : 𝕂} (hδ : 0 < δ)
    {I : Interpretation 𝕂 strSig (d + 2)}
    (h : ∀ ρ ∈ ratSys d E, I.Orients J δ (strT ρ.1) (strT ρ.2)) :
    ∃ μ : ℕ → 𝕂, (∀ k, 0 < μ k) ∧ SolvesK μ E := by
  obtain ⟨M, hM⟩ : ∃ M, M = lmat I := ⟨_, rfl⟩
  have hle : ∀ l r, (l, r) ∈ ratSys d E → EntryLe (matW M r) (matW M l) := fun l r hr => by
    rw [hM]
    exact matW_le_of_weak (h _ hr).weak
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = M 0 := ⟨_, rfl⟩
  have base : ∀ {l r : List ℕ}, (l, r) ∈ baseR d → EntryLe (matW M r) (matW M l) := fun hr => hle _ _ (mem_baseR hr)
  have hQ1 : EntryLe 1 Q := by
    have h1 := base (l := [0]) (r := []) (by simp [baseR])
    rwa [matW_single, matW_nil, ← hQd] at h1
  have hQ0 : EntryLe (M 1) Q := by
    have h1 := base (l := [0]) (r := [1]) (by simp [baseR])
    rwa [matW_single, matW_single, ← hQd] at h1
  have h11 : EntryLe 1 (M 1) := by
    have h1 := base (l := [1]) (r := []) (by simp [baseR])
    rwa [matW_single, matW_nil] at h1
  have h21 : EntryLe 1 (M 2) := by
    have h1 := base (l := [2]) (r := []) (by simp [baseR])
    rwa [matW_single, matW_nil] at h1
  have h31 : EntryLe 1 (M 3) := by
    have h1 := base (l := [3]) (r := []) (by simp [baseR])
    rwa [matW_single, matW_nil] at h1
  have htr : EntryLe (M 2 * (Q ^ (d + 2) * M 1)) (Q ^ (d + 2) * M 2) := by
    have h1 := base (l := rep [0] (d + 2) ++ [2]) (r := 2 :: (rep [0] (d + 2) ++ [1])) (by simp [baseR])
    simp only [matW_cons, matW_append, matW_rep, matW_nil, mul_one] at h1
    rwa [← hQd] at h1
  have hQ : ∀ i, 1 ≤ Q i i := fun i => by
    have h1 := hQ1 i i
    rwa [Matrix.one_apply_eq] at h1
  have hN : bl Q (M 1) = 1 := bl_unit hQ h11 h21 htr
  have T1 : Tri Q (M 1) := tri_of_le hQ hQ0
  have Tz : ∀ z ∈ coreL d E, Tri Q (M z) := fun z hz => by
    have h1 := hle [0] [z] (mem_coreR hz List.mem_cons_self)
    rw [matW_single, matW_single, ← hQd] at h1
    exact tri_of_le hQ h1
  have Tp : ∀ i, 2 ≤ i → ∀ a ∈ pl d i, Tri Q (M a) := fun i hi a ha => by
    unfold pl at ha
    split_ifs at ha with h1
    · have h2 := hle [0] (pl d (i - 2 + 2)) (mem_projR (by omega))
      rw [Nat.sub_add_cancel hi, pl, if_pos h1, matW_single, matW_single, ← hQd] at h2
      rw [List.mem_singleton.1 ha]
      exact tri_of_le hQ h2
    · exact absurd ha (List.not_mem_nil)
  -- the parts of the letters between places that reach each other
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → Matrix (Fin (d + 2)) (Fin (d + 2)) 𝕂, Z = fun a => bl Q (M a) := ⟨_, rfl⟩
  have hbl : ∀ w : List ℕ, (∀ a ∈ w, Tri Q (M a)) → bl Q (matW M w) = matW Z w := fun w hw => by
    rw [hZ]
    exact bl_matW hQ w hw
  have dom : ∀ u v : List ℕ, (∀ a ∈ u, Tri Q (M a)) → (∀ a ∈ v, Tri Q (M a)) → (u ++ [1], v) ∈ ratSys d E →
      EntryLe (matW Z v) (matW Z u) := fun u v hu hv hr => by
    have h1 := bl_mono (Q := Q) (hle _ _ hr)
    rwa [matW_append, matW_single, bl_mul hQ (tri_matW hQ u hu) T1, hN, mul_one, hbl u hu, hbl v hv] at h1
  have heq : ∀ u v : List ℕ, (∀ a ∈ u, Tri Q (M a)) → (∀ a ∈ v, Tri Q (M a)) → (u, v) ∈ wordEqs d E →
      matW Z u = matW Z v := fun u v hu hv hr => by
    have h1 := dom u v hu hv (mem_eqE hr List.mem_cons_self)
    have h2 := dom v u hv hu (mem_eqE hr (List.mem_cons_of_mem _ List.mem_cons_self))
    ext i j
    exact le_antisymm (h2 i j) (h1 i j)
  have app : ∀ {u v : List ℕ}, (∀ a ∈ u, Tri Q (M a)) → (∀ a ∈ v, Tri Q (M a)) → ∀ a ∈ u ++ v, Tri Q (M a) :=
    fun hu hv a ha => (List.mem_append.1 ha).elim (hu a) (hv a)
  -- the chain of projections
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Matrix (Fin (d + 2)) (Fin (d + 2)) 𝕂, F = fun i => matW Z (pl d i) := ⟨_, rfl⟩
  have hFl : F (d + 2) = 1 := by
    rw [hF]
    show matW Z (pl d (d + 2)) = 1
    rw [pl, if_neg (by omega), matW_nil]
  have rel : ∀ i, 2 ≤ i → i ≤ d + 1 → F i * F i = F i ∧ F i * F (i + 1) = F i ∧ F (i + 1) * F i = F i := by
    intro i h1 h2
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    have a1 := Tp (k + 2) h1
    have a2 := Tp (k + 3) (by omega)
    have hk : k < d := by omega
    rw [hF]
    refine ⟨?_, ?_, ?_⟩
    · show matW Z _ * matW Z _ = matW Z _
      rw [← matW_append]
      exact heq _ _ (app a1 a1) a1 (mem_pairsP hk List.mem_cons_self)
    · show matW Z _ * matW Z _ = matW Z _
      rw [← matW_append]
      exact heq _ _ (app a1 a2) a1 (mem_pairsP hk (List.mem_cons_of_mem _ List.mem_cons_self))
    · show matW Z _ * matW Z _ = matW Z _
      rw [← matW_append]
      exact heq _ _ (app a2 a1) a1 (mem_pairsP hk (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))
  have idem : ∀ i, 2 ≤ i → i ≤ d + 2 → F i * F i = F i := fun i h1 h2 => by
    rcases Nat.lt_or_ge i (d + 2) with h3 | h3
    · exact (rel i h1 (by omega)).1
    · rw [show i = d + 2 by omega, hFl, mul_one]
  have hne : ∀ i, 2 ≤ i → i ≤ d + 1 → F (i + 1) ≠ F i := by
    intro i h1 h2 h3
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    have a1 := Tp (k + 2) h1
    have a2 := Tp (k + 3) (by omega)
    have h4 : bl Q (matW M (pl d (k + 3))) = bl Q (matW M (pl d (k + 2))) := by
      rw [hbl _ a2, hbl _ a1]
      rwa [hF] at h3
    have h5 : bl Q (matW M (pl d (k + 3))) * bl Q (matW M (pl d (k + 3))) = bl Q (matW M (pl d (k + 3))) := by
      rw [hbl _ a2]
      have := idem (k + 3) (by omega) (by omega)
      rwa [hF] at this
    have h6 := drop_step hQ (tri_matW hQ _ a2) h4 h5
    refine not_orients_of_le hδ ?_ (h _ (mem_sepR (E := E) (show k < d by omega)))
    obtain ⟨a, ha⟩ : ∃ a, a = rep (pl d (k + 3)) (d + 2) := ⟨_, rfl⟩
    have h7 : matW M a = matW M (pl d (k + 3)) ^ (d + 2) := by rw [ha, matW_rep]
    rw [← h7, hM] at h6
    show ∀ m, wvec I (4 :: (rep (pl d (k + 3)) (d + 2) ++ [5])) m ≤
      wvec I (4 :: (rep (pl d (k + 3)) (d + 2) ++ (pl d (k + 2) ++ (rep (pl d (k + 3)) (d + 2) ++ [5])))) m
    rw [← ha]
    intro m
    show (lmat I 4 *ᵥ wvec I (a ++ [5])) m + lvec I 4 m ≤
      (lmat I 4 *ᵥ wvec I (a ++ (pl d (k + 2) ++ (a ++ [5])))) m + lvec I 4 m
    refine add_le_add (mulVec_le (EntryLe.refl _) (fun j => ?_) m) le_rfl
    rw [wvec_append I a, wvec_append I a (pl d (k + 2) ++ (a ++ [5])), wvec_append I (pl d (k + 2)),
      wvec_append I a, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    have h8 := mulVec_le h6 (fun j => le_refl (wvec I [5] j)) j
    simp only [Pi.add_apply]
    refine add_le_add (h8.trans ?_) le_rfl
    exact (le_add_of_nonneg_right (zero_le _)).trans (le_add_of_nonneg_right (zero_le _))
  obtain ⟨hE, n, hn, ht⟩ := chain_trace φ hFl rel hne
  obtain ⟨B, C, hBC, hCB⟩ := idem_split φ n (F 2) hE ht
  have p2 := Tp 2 le_rfl
  have s1 : ∀ z ∈ coreL d E, Z z * F 2 = Z z := fun z hz => by
    have h1 := heq (z :: pl d 2) [z] (fun a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ Tz z hz) (p2 a))
      (fun a ha => List.mem_singleton.1 ha ▸ Tz z hz) (mem_pairsS hz List.mem_cons_self)
    rw [matW_cons, matW_single] at h1
    rw [hF]
    exact h1
  have s2 : ∀ z ∈ coreL d E, F 2 * Z z = Z z := fun z hz => by
    have h1 := heq (pl d 2 ++ [z]) [z] (app p2 fun a ha => List.mem_singleton.1 ha ▸ Tz z hz)
      (fun a ha => List.mem_singleton.1 ha ▸ Tz z hz)
      (mem_pairsS hz (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [matW_append, matW_single] at h1
    rw [hF]
    exact h1
  -- the representation with at most two rows
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → Matrix (Fin n) (Fin n) 𝕂, ρ = fun a => C * Z a * B := ⟨_, rfl⟩
  have cw : ∀ w : List ℕ, (∀ a ∈ w, a ∈ coreL d E) → C * matW Z w * B = matW ρ w := fun w hw => by
    rw [hρ]
    exact corner_word hCB w fun a ha => by rw [hBC, s1 a (hw a ha)]
  have c2 : C * F 2 * B = 1 := by rw [← hBC, ← Matrix.mul_assoc, hCB, Matrix.one_mul, hCB]
  have req : ∀ u v : List ℕ, (∀ a ∈ u, a ∈ coreL d E) → (∀ a ∈ v, a ∈ coreL d E) → (u, v) ∈ wordEqs d E →
      matW ρ u = matW ρ v := fun u v hu hv hr => by
    rw [← cw u hu, ← cw v hv, heq u v (fun a ha => Tz a (hu a ha)) (fun a ha => Tz a (hv a ha)) hr]
  have k6 : (6 : ℕ) ∈ coreL d E := core_three (Or.inl rfl)
  have k7 : (7 : ℕ) ∈ coreL d E := core_three (Or.inr (Or.inl rfl))
  have k8 : (8 : ℕ) ∈ coreL d E := core_three (Or.inr (Or.inr rfl))
  have ge1 : ∀ z ∈ coreL d E, ∀ i, 1 ≤ ρ z i i := fun z hz i => by
    have h1 := dom [z] (pl d 2) (fun a ha => List.mem_singleton.1 ha ▸ Tz z hz) p2
      (mem_coreR hz (List.mem_cons_of_mem _ List.mem_cons_self))
    have h2 := corner_mono B C h1 i i
    have h3 : C * matW Z (pl d 2) * B = 1 := by
      have := c2
      rwa [hF] at this
    rw [h3, Matrix.one_apply_eq, matW_single] at h2
    rw [hρ]
    exact h2
  have two : ∀ {x y : ℕ}, x ∈ coreL d E → y ∈ coreL d E → ∀ a ∈ [x, y], a ∈ coreL d E := fun hx hy a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hx
    · exact List.mem_singleton.1 ha ▸ hy
  have con : ∀ {x : ℕ} {w : List ℕ}, x ∈ coreL d E → (∀ a ∈ w, a ∈ coreL d E) → ∀ a ∈ x :: w, a ∈ coreL d E :=
    fun hx hw a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ hx) (hw a)
  -- a vector that the product of the first two letters doubles
  obtain ⟨c, hc⟩ : ∃ c, c = lvec I 3 := ⟨_, rfl⟩
  have gr := h _ (mem_baseR (E := E) (show (([6, 7, 3], [3, 3, 6, 7]) : List ℕ × List ℕ) ∈ baseR d by simp [baseR]))
  obtain ⟨f, hf⟩ : ∃ f, f = M 6 *ᵥ lvec I 7 + lvec I 6 := ⟨_, rfl⟩
  have wl : wvec I [6, 7, 3] = (M 6 * M 7) *ᵥ c + f := by
    show lmat I 6 *ᵥ (lmat I 7 *ᵥ (lmat I 3 *ᵥ (0 : Fin (d + 2) → 𝕂) + lvec I 3) + lvec I 7) + lvec I 6 = _
    rw [Matrix.mulVec_zero, zero_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← hM, ← hc, hf, add_assoc]
  have wr : wvec I [3, 3, 6, 7] = M 3 *ᵥ (M 3 *ᵥ f + c) + c := by
    show lmat I 3 *ᵥ (lmat I 3 *ᵥ (lmat I 6 *ᵥ (lmat I 7 *ᵥ (0 : Fin (d + 2) → 𝕂) + lvec I 7) + lvec I 6) +
      lvec I 3) + lvec I 3 = _
    rw [Matrix.mulVec_zero, zero_add, ← hM, ← hc, hf]
  have up : ∀ (v : Fin (d + 2) → 𝕂) i, v i ≤ (M 3 *ᵥ v) i := fun v i => by
    have h1 := mulVec_le h31 (fun j => le_refl (v j)) i
    rwa [Matrix.one_mulVec] at h1
  have low : ∀ i, f i + c i + c i ≤ wvec I [3, 3, 6, 7] i := fun i => by
    rw [wr]
    show f i + c i + c i ≤ (M 3 *ᵥ (M 3 *ᵥ f + c)) i + c i
    exact add_le_add ((add_le_add (up f i) le_rfl).trans (up (M 3 *ᵥ f + c) i)) le_rfl
  have dbl : ∀ i, 2 * c i ≤ ((M 6 * M 7) *ᵥ c) i := fun i => by
    have h1 := (low i).trans (wvec_le_of_weak gr.weak i)
    rw [wl] at h1
    have h2 : f i + 2 * c i ≤ f i + ((M 6 * M 7) *ᵥ c) i := by
      calc f i + 2 * c i = f i + c i + c i := by ring
        _ ≤ ((M 6 * M 7) *ᵥ c) i + f i := h1
        _ = f i + ((M 6 * M 7) *ᵥ c) i := add_comm _ _
    exact le_of_add_le_add_left h2
  have hc0 : c ≠ 0 := fun h0 => by
    refine not_orients_of_le hδ (fun i => ?_) gr
    refine le_trans (le_of_eq ?_) (low i)
    rw [wl, h0]
    show ((M 6 * M 7) *ᵥ (0 : Fin (d + 2) → 𝕂)) i + f i = f i + 0 + 0
    rw [Matrix.mulVec_zero, Pi.zero_apply, zero_add, add_zero, add_zero]
  obtain ⟨v, hv0, hv⟩ := growth_class hQ ((Tz 6 k6).mul hQ (Tz 7 k7)) hc0 dbl
  have hH : bl Q (M 6 * M 7) = Z 6 * Z 7 := by rw [bl_mul hQ (Tz 6 k6) (Tz 7 k7), hZ]
  rw [hH] at hv
  obtain ⟨v', hv'⟩ : ∃ v', v' = (Z 6 * Z 7) *ᵥ v := ⟨_, rfl⟩
  have g1 : F 2 *ᵥ v' = v' := by rw [hv', Matrix.mulVec_mulVec, ← mul_assoc, s2 6 k6]
  have g2 : B *ᵥ (C *ᵥ v') = v' := by rw [Matrix.mulVec_mulVec, hBC, g1]
  have g3 : v' ≠ 0 := fun h0 => hv0 (funext fun i => by
    have h1 := hv i
    rw [← hv', h0, Pi.zero_apply] at h1
    exact (mul_eq_zero.1 (le_antisymm h1 (zero_le _))).resolve_left two_ne_zero)
  have g4 : C *ᵥ v' ≠ 0 := fun h0 => g3 (by rw [← g2, h0, Matrix.mulVec_zero])
  have g5 : ∀ i, 2 * v' i ≤ ((Z 6 * Z 7) *ᵥ v') i := fun i => by
    have h1 : ((Z 6 * Z 7) *ᵥ fun j => 2 * v j) i ≤ ((Z 6 * Z 7) *ᵥ v') i :=
      mulVec_le (EntryLe.refl _) (fun j => by rw [hv']; exact hv j) i
    refine le_trans (le_of_eq ?_) h1
    rw [hv']
    show 2 * ∑ j, (Z 6 * Z 7) i j * v j = ∑ j, (Z 6 * Z 7) i j * (2 * v j)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have g6 : ∀ i, 2 * (C *ᵥ v') i ≤ ((ρ 6 * ρ 7) *ᵥ (C *ᵥ v')) i := fun i => by
    have h1 : (ρ 6 * ρ 7) *ᵥ (C *ᵥ v') = C *ᵥ ((Z 6 * Z 7) *ᵥ v') := by
      have h2 : ρ 6 * ρ 7 = C * (Z 6 * Z 7) * B := by
        have h3 := cw [6, 7] (two k6 k7)
        rw [matW_cons, matW_single, matW_cons, matW_single] at h3
        exact h3.symm
      rw [h2, ← Matrix.mulVec_mulVec, g2, ← Matrix.mulVec_mulVec]
    rw [h1]
    show 2 * ∑ j, C i j * v' j ≤ ∑ j, C i j * ((Z 6 * Z 7) *ᵥ v') j
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc 2 * (C i j * v' j) = C i j * (2 * v' j) := by ring
      _ ≤ C i j * ((Z 6 * Z 7) *ᵥ v') j := mul_le_mul_of_nonneg_left (g5 j) (zero_le _)
  have six : ∀ {v w : List ℕ}, (∀ a ∈ v, a ∈ coreL d E) → (∀ a ∈ w, a ∈ coreL d E) →
      ∀ a ∈ v ++ w, a ∈ coreL d E := fun hv hw a ha => (List.mem_append.1 ha).elim (hv a) (hw a)
  refine solves_of_corner (d := d) hn (ρ := ρ) ge1 ?_ ?_ g4 g6 (fun k hk => ?_) (fun r hr => ?_) fun r hr => ?_
  · have h1 := req [8, 6] [6, 6, 8] (two k8 k6) (con k6 (two k6 k8)) (mem_pairsD List.mem_cons_self)
    rwa [matW_cons, matW_single, matW_cons, matW_cons, matW_single] at h1
  · have h1 := req [7, 8] [8, 7, 7] (two k7 k8) (con k8 (two k7 k7))
      (mem_pairsD (List.mem_cons_of_mem _ List.mem_cons_self))
    rwa [matW_cons, matW_single, matW_cons, matW_cons, matW_single] at h1
  · have h1 := req _ _ (two (core_xl hk) k6) (two (core_yl hk) (core_xl hk)) (mem_pairsX hk)
    rwa [matW_cons, matW_single, matW_cons, matW_single] at h1
  · obtain ⟨b1, b2⟩ := vars_plus hr
    have w1 := core_words (d := d) b2
    have h1 := req _ _ (con (core_yl b1) w1) (con k6 (six w1 fun a ha => List.mem_singleton.1 ha ▸ k6))
      (mem_pairsE (List.mem_append_left _ (List.mem_map.2 ⟨r, hr, rfl⟩)))
    rwa [matW_cons, matW_cons, matW_append, matW_single] at h1
  · obtain ⟨b1, b2⟩ := vars_mono hr
    have w1 := core_words (d := d) b1
    have w2 := core_words (d := d) b2
    constructor
    · have h1 := req _ _ (six w1 w2) (six w2 w1)
        (mem_pairsE (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩)))
      rwa [matW_append, matW_append] at h1
    · have h1 := req _ _ (six w1 (con k6 w2)) (six w2 (con k6 w1))
        (mem_pairsE (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ List.mem_cons_self⟩)))
      rwa [matW_append, matW_append, matW_cons, matW_cons] at h1

end Extract

end ObservationBoundary.Meta.MatrixTermination
