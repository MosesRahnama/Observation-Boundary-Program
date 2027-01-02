/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.OneStringRule
import ObservationBoundary.Meta.MatrixTermination.StringFixedReduction

set_option autoImplicit false

/-!
# Linear functions and string rewriting

For a list of equations `y = 1 + w` and `u = w` between products of unknowns the file gives a finite string
rewriting system. Linear functions over the natural numbers orient the system if and only if the equations
have a solution in positive natural numbers. The leading coefficients may be zero in one direction, and they
are positive in the other direction. The system terminates if the equations `y = 1 + w` alone have a
solution, and it is computed from the equations.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

/-! ## Values of words -/

section Values

variable {m c : ℕ → ℕ}

theorem linVal_append (m c : ℕ → ℕ) (u v : List ℕ) (x : ℕ) :
    linVal m c (u ++ v) x = linVal m c u (linVal m c v x) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    show m a * linVal m c (u ++ v) x + c a = m a * linVal m c u (linVal m c v x) + c a
    rw [ih]

theorem slope_const {l r : List ℕ} (h : ∀ x, linVal m c r x < linVal m c l x) :
    (r.map m).prod ≤ (l.map m).prod ∧ linVal m c r 0 < linVal m c l 0 := by
  refine ⟨?_, h 0⟩
  by_contra h1
  have h2 := h (linVal m c l 0)
  rw [linVal_eq m c r, linVal_eq m c l (linVal m c l 0)] at h2
  have h3 := Nat.mul_le_mul_right (linVal m c l 0) (Nat.succ_le_of_lt (not_le.1 h1))
  rw [Nat.succ_mul] at h3
  omega

theorem linVal_lt_ctx (hm : ∀ a, 1 ≤ m a) {x y : ℕ} (h : x < y) (w : List ℕ) :
    linVal m c w x < linVal m c w y := by
  induction w with
  | nil => exact h
  | cons a w ih => exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left ih (hm a)) _

end Values

/-! ## The system -/

section System

/-- The number of the letter of an unknown. The letters `o`, `e`, `a`, `c` have the numbers `3` to `6`. -/
def uv (k : ℕ) : ℕ := 7 + k

/-- The rules for an equation `y = 1 + w`. -/
def plusQ (r : ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  [(3 :: (r.2.map uv ++ [uv r.1]), uv r.1 :: r.2.map uv),
   (3 :: uv r.1 :: r.2.map uv, r.2.map uv ++ [uv r.1]),
   (3 :: 3 :: 3 :: 3 :: (r.2.map uv ++ [3, 3, 3, uv r.1]), uv r.1 :: 3 :: 3 :: 3 :: r.2.map uv),
   (3 :: uv r.1 :: 3 :: 3 :: 3 :: r.2.map uv, 3 :: 3 :: 3 :: (r.2.map uv ++ [3, 3, 3, uv r.1]))]

/-- The rules for an equation `u = w`. -/
def monoQ (r : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  [(4 :: r.1.map uv, r.2.map uv), (4 :: r.2.map uv, r.1.map uv)]

/-- The rules without unknowns. -/
def fewQ : List (List ℕ × List ℕ) := [([3], []), ([4], []), ([3, 5], []), ([3, 6], []), ([5, 6], [6, 5, 4])]

/-- The string rewriting system of a list of equations. -/
def linSys (E : Eqs) : List (List ℕ × List ℕ) :=
  fewQ ++ ((vars E).map (fun k => ([3, uv k], [])) ++ (E.1.flatMap plusQ ++ E.2.flatMap monoQ))

variable {E : Eqs}

theorem mem_fewQ {ρ : List ℕ × List ℕ} (h : ρ ∈ fewQ) : ρ ∈ linSys E := List.mem_append_left _ h

theorem mem_varQ {k : ℕ} (h : k ∈ vars E) : ([3, uv k], []) ∈ linSys E :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨k, h, rfl⟩))

theorem mem_plusQ {ρ : List ℕ × List ℕ} {r : ℕ × List ℕ} (hr : r ∈ E.1) (h : ρ ∈ plusQ r) : ρ ∈ linSys E :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨r, hr, h⟩)))

theorem mem_monoQ {ρ : List ℕ × List ℕ} {r : List ℕ × List ℕ} (hr : r ∈ E.2) (h : ρ ∈ monoQ r) :
    ρ ∈ linSys E :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, h⟩)))

theorem cases_linSys {ρ : List ℕ × List ℕ} (h : ρ ∈ linSys E) : ρ ∈ fewQ ∨ (∃ k, ρ = ([3, uv k], [])) ∨
    (∃ r ∈ E.1, ρ ∈ plusQ r) ∨ ∃ r ∈ E.2, ρ ∈ monoQ r := by
  rcases List.mem_append.1 h with h | h
  · exact Or.inl h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨k, _, h⟩ := List.mem_map.1 h
    exact Or.inr (Or.inl ⟨k, h.symm⟩)
  rcases List.mem_append.1 h with h | h
  · obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 h
    exact Or.inr (Or.inr (Or.inl ⟨r, hr, h⟩))
  · obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 h
    exact Or.inr (Or.inr (Or.inr ⟨r, hr, h⟩))

/-- The four inequalities of an equation `y = 1 + w` force the equation for the leading coefficients. -/
theorem succ_of_four {W C y z g : ℕ} (h1 : y * C + z < W * z + C + g) (h2 : W * z + C < y * C + z + g)
    (h3 : y * (C + 3 * g) + z < W * (z + 3 * g) + C + 4 * g)
    (h4 : W * (z + 3 * g) + C + 3 * g < y * (C + 3 * g) + z + g) : y = 1 + W := by
  have e1 : y * (C + 3 * g) = y * C + 3 * (y * g) := by ring
  have e2 : W * (z + 3 * g) = W * z + 3 * (W * g) := by ring
  rw [e1, e2] at h3 h4
  have h5 : (3 * y) * g < (5 + 3 * W) * g := by
    have e3 : (3 * y) * g = 3 * (y * g) := by ring
    have e4 : (5 + 3 * W) * g = 5 * g + 3 * (W * g) := by ring
    omega
  have h6 : (3 + 3 * W) * g < (2 + 3 * y) * g := by
    have e3 : (3 + 3 * W) * g = 3 * g + 3 * (W * g) := by ring
    have e4 : (2 + 3 * y) * g = 2 * g + 3 * (y * g) := by ring
    omega
  have h7 := Nat.lt_of_mul_lt_mul_right h5
  have h8 := Nat.lt_of_mul_lt_mul_right h6
  omega

theorem one_of_slope {o y W : ℕ} (ho : 1 ≤ o) (hy : 1 ≤ y) (hW : 1 ≤ W)
    (h : o * (o * (o * (W * (o * (o * (o * (y * 1))))))) ≤ o * (y * (o * (o * (o * W))))) : o = 1 := by
  have h2 : (o * o * o * o * y * W) * (o * o) ≤ (o * o * o * o * y * W) * 1 := by
    calc (o * o * o * o * y * W) * (o * o) = o * (o * (o * (W * (o * (o * (o * (y * 1))))))) := by ring
      _ ≤ o * (y * (o * (o * (o * W)))) := h
      _ = (o * o * o * o * y * W) * 1 := by ring
  have h3 : 0 < o * o * o * o * y * W := by positivity
  exact le_antisymm ((Nat.le_mul_of_pos_left o ho).trans (Nat.le_of_mul_le_mul_left h2 h3)) ho

/-- The equation for the leading coefficients from the four rules of an equation `y = 1 + w`. -/
theorem succ_of_rules {m c : ℕ → ℕ} (ho : m 3 = 1) (w : List ℕ) (y : ℕ)
    (h1 : linVal m c (y :: w) 0 < linVal m c (3 :: (w ++ [y])) 0)
    (h2 : linVal m c (w ++ [y]) 0 < linVal m c (3 :: y :: w) 0)
    (h3 : linVal m c (y :: 3 :: 3 :: 3 :: w) 0 < linVal m c (3 :: 3 :: 3 :: 3 :: (w ++ [3, 3, 3, y])) 0)
    (h4 : linVal m c (3 :: 3 :: 3 :: (w ++ [3, 3, 3, y])) 0 < linVal m c (3 :: y :: 3 :: 3 :: 3 :: w) 0) :
    m y = 1 + (w.map m).prod := by
  have e1 : linVal m c (w ++ [y]) 0 = (w.map m).prod * c y + linVal m c w 0 := by
    rw [linVal_append]
    show linVal m c w (m y * 0 + c y) = _
    rw [mul_zero, zero_add, linVal_eq m c w (c y)]
  have e2 : linVal m c (w ++ [3, 3, 3, y]) 0 = (w.map m).prod * (c y + 3 * c 3) + linVal m c w 0 := by
    rw [linVal_append]
    show linVal m c w (m 3 * (m 3 * (m 3 * (m y * 0 + c y) + c 3) + c 3) + c 3) = _
    rw [ho, one_mul, one_mul, one_mul, mul_zero, zero_add, show c y + c 3 + c 3 + c 3 = c y + 3 * c 3 by ring,
      linVal_eq m c w (c y + 3 * c 3)]
  have f1 : linVal m c (3 :: (w ++ [y])) 0 = (w.map m).prod * c y + linVal m c w 0 + c 3 := by
    show m 3 * linVal m c (w ++ [y]) 0 + c 3 = _
    rw [ho, one_mul, e1]
  have f2 : linVal m c (3 :: y :: w) 0 = m y * linVal m c w 0 + c y + c 3 := by
    show m 3 * (m y * linVal m c w 0 + c y) + c 3 = _
    rw [ho, one_mul]
  have f3 : linVal m c (3 :: 3 :: 3 :: 3 :: (w ++ [3, 3, 3, y])) 0 =
      (w.map m).prod * (c y + 3 * c 3) + linVal m c w 0 + 4 * c 3 := by
    show m 3 * (m 3 * (m 3 * (m 3 * linVal m c (w ++ [3, 3, 3, y]) 0 + c 3) + c 3) + c 3) + c 3 = _
    rw [ho, one_mul, one_mul, one_mul, one_mul, e2]
    ring
  have f4 : linVal m c (3 :: 3 :: 3 :: (w ++ [3, 3, 3, y])) 0 =
      (w.map m).prod * (c y + 3 * c 3) + linVal m c w 0 + 3 * c 3 := by
    show m 3 * (m 3 * (m 3 * linVal m c (w ++ [3, 3, 3, y]) 0 + c 3) + c 3) + c 3 = _
    rw [ho, one_mul, one_mul, one_mul, e2]
    ring
  have f5 : linVal m c (y :: 3 :: 3 :: 3 :: w) 0 = m y * (linVal m c w 0 + 3 * c 3) + c y := by
    show m y * (m 3 * (m 3 * (m 3 * linVal m c w 0 + c 3) + c 3) + c 3) + c y = _
    rw [ho, one_mul, one_mul, one_mul]
    ring
  have f6 : linVal m c (3 :: y :: 3 :: 3 :: 3 :: w) 0 = m y * (linVal m c w 0 + 3 * c 3) + c y + c 3 := by
    show m 3 * linVal m c (y :: 3 :: 3 :: 3 :: w) 0 + c 3 = _
    rw [ho, one_mul, f5]
  rw [f1] at h1
  rw [e1, f2] at h2
  rw [f5, f3] at h3
  rw [f4, f6] at h4
  exact succ_of_four h1 h2 h3 h4

/-- Linear functions over the natural numbers that orient the system give a solution of the equations
in positive numbers. -/
theorem solves_of_linear {m c : ℕ → ℕ} (h : ∀ ρ ∈ linSys E, ∀ x, linVal m c ρ.2 x < linVal m c ρ.1 x) :
    ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E := by
  have pos : ∀ {a b : ℕ}, 1 ≤ a * (b * 1) → 1 ≤ b := fun {a b} h => Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul, mul_zero] at h
    exact absurd h (Nat.not_succ_le_zero 0)
  have h3 : 1 ≤ m 3 := by
    have h1 : 1 ≤ m 3 * 1 := (slope_const (h ([3], []) (mem_fewQ (by simp [fewQ])))).1
    rwa [mul_one] at h1
  have h5 : 1 ≤ m 5 := pos (slope_const (h ([3, 5], []) (mem_fewQ (by simp [fewQ])))).1
  have h6 : 1 ≤ m 6 := pos (slope_const (h ([3, 6], []) (mem_fewQ (by simp [fewQ])))).1
  have hv : ∀ k ∈ vars E, 1 ≤ m (uv k) := fun k hk => pos (slope_const (h ([3, uv k], []) (mem_varQ hk))).1
  have h4 : 1 ≤ m 4 := by
    have h1 : 1 ≤ m 4 * 1 := (slope_const (h ([4], []) (mem_fewQ (by simp [fewQ])))).1
    rwa [mul_one] at h1
  have he : m 4 = 1 := by
    have h1 : m 6 * (m 5 * (m 4 * 1)) ≤ m 5 * (m 6 * 1) :=
      (slope_const (h ([5, 6], [6, 5, 4]) (mem_fewQ (by simp [fewQ])))).1
    have h2 : (m 5 * m 6) * m 4 ≤ (m 5 * m 6) * 1 := by
      calc (m 5 * m 6) * m 4 = m 6 * (m 5 * (m 4 * 1)) := by ring
        _ ≤ m 5 * (m 6 * 1) := h1
        _ = (m 5 * m 6) * 1 := by ring
    exact le_antisymm (Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos h5 h6)) h4
  let μ : ℕ → ℕ := fun k => if k ∈ vars E then m (uv k) else 1
  have hμ : ∀ k, 1 ≤ μ k := fun k => by
    show 1 ≤ if k ∈ vars E then m (uv k) else 1
    split_ifs with hk
    · exact hv k hk
    · exact le_rfl
  have hw : ∀ w : List ℕ, (∀ k ∈ w, k ∈ vars E) → ((w.map uv).map m).prod = (w.map μ).prod := fun w hw => by
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun k hk => (if_pos (hw k hk)).symm)
  refine ⟨μ, hμ, fun r hr => ?_, fun r hr => ?_⟩
  · have hy : r.1 ∈ vars E := List.mem_append_left _ (List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩)
    have hr2 : ∀ k ∈ r.2, k ∈ vars E := fun k hk =>
      List.mem_append_left _ (List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ hk⟩)
    rw [← hw r.2 hr2, show μ r.1 = m (uv r.1) from if_pos hy]
    have hW : 1 ≤ ((r.2.map uv).map m).prod := by
      rw [hw r.2 hr2]
      exact prod_pos_map hμ r.2
    have hY := hv r.1 hy
    have r1 := slope_const (h _ (mem_plusQ hr List.mem_cons_self))
    have r2 := slope_const (h _ (mem_plusQ hr (List.mem_cons_of_mem _ List.mem_cons_self)))
    have r3 := slope_const (h _ (mem_plusQ hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))))
    have r4 := slope_const (h _ (mem_plusQ hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))
    have ho : m 3 = 1 := by
      have h1 := r4.1
      simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons, List.prod_append, List.prod_nil]
        at h1
      exact one_of_slope h3 hY hW h1
    exact succ_of_rules ho _ _ r1.2 r2.2 r3.2 r4.2
  · have hr1 : ∀ k ∈ r.1, k ∈ vars E := fun k hk =>
      List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, List.mem_append_left _ hk⟩)
    have hr2 : ∀ k ∈ r.2, k ∈ vars E := fun k hk =>
      List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, List.mem_append_right _ hk⟩)
    have r1 := (slope_const (h _ (mem_monoQ hr List.mem_cons_self))).1
    have r2 := (slope_const (h _ (mem_monoQ hr (List.mem_cons_of_mem _ List.mem_cons_self)))).1
    rw [List.map_cons, List.prod_cons, he, one_mul] at r1 r2
    rw [← hw r.1 hr1, ← hw r.2 hr2]
    exact le_antisymm r2 r1

/-! ## The linear functions of a solution -/

/-- The leading coefficients: `a` has two, an unknown has its value, all other letters have one. -/
def lM (μ : ℕ → ℕ) (a : ℕ) : ℕ := if a = 5 then 2 else if 7 ≤ a then μ (a - 7) else 1

/-- The constants. -/
def lC (a : ℕ) : ℕ := if a = 3 then 1 else if a = 4 then 1 else if a = 6 then 3 else 0

variable {μ : ℕ → ℕ}

theorem lM_uv (k : ℕ) : lM μ (uv k) = μ k := by
  unfold lM uv
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem lC_uv (k : ℕ) : lC (uv k) = 0 := by
  unfold lC uv
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem lM_pos (hμ : ∀ k, 1 ≤ μ k) (a : ℕ) : 1 ≤ lM μ a := by
  unfold lM
  split_ifs
  · exact one_le_two
  · exact hμ _
  · exact le_rfl

theorem linVal_uv (w : List ℕ) (x : ℕ) : linVal (lM μ) lC (w.map uv) x = (w.map μ).prod * x := by
  induction w with
  | nil => exact (one_mul x).symm
  | cons k w ih =>
    show lM μ (uv k) * linVal (lM μ) lC (w.map uv) x + lC (uv k) = μ k * (w.map μ).prod * x
    rw [ih, lM_uv, lC_uv, add_zero, mul_assoc]

theorem low_few (hμ : ∀ k, 1 ≤ μ k) {ρ : List ℕ × List ℕ} (h : ρ ∈ fewQ ∨ ∃ k, ρ = ([3, uv k], [])) (x : ℕ) :
    linVal (lM μ) lC ρ.2 x < linVal (lM μ) lC ρ.1 x := by
  rcases h with h | ⟨k, rfl⟩
  · simp only [fewQ, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · show x < 1 * x + 1
      omega
    · show x < 1 * x + 1
      omega
    · show x < 1 * (2 * x + 0) + 1
      omega
    · show x < 1 * (1 * x + 3) + 1
      omega
    · show 1 * (2 * (1 * x + 1) + 0) + 3 < 2 * (1 * x + 3) + 0
      omega
  · show x < 1 * (lM μ (uv k) * x + lC (uv k)) + 1
    rw [lM_uv, lC_uv, one_mul, add_zero]
    exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left x (hμ k))

theorem low_plusQ {r : ℕ × List ℕ} (h : μ r.1 = 1 + (r.2.map μ).prod) {ρ : List ℕ × List ℕ}
    (hρ : ρ ∈ plusQ r) (x : ℕ) : linVal (lM μ) lC ρ.2 x < linVal (lM μ) lC ρ.1 x := by
  have e3 : lM μ 3 = 1 := rfl
  have c3 : lC 3 = 1 := rfl
  simp only [plusQ, List.mem_cons, List.not_mem_nil, or_false] at hρ
  obtain ⟨W, hW⟩ : ∃ W, W = (r.2.map μ).prod := ⟨_, rfl⟩
  rw [← hW] at h
  rcases hρ with rfl | rfl | rfl | rfl
  all_goals
    simp only [linVal, linVal_append, linVal_uv, lM_uv, lC_uv, e3, c3, one_mul, add_zero]
    rw [← hW, h]
  · have e : (1 + W) * (W * x) = W * ((1 + W) * x) := by ring
    omega
  · have e : (1 + W) * (W * x) = W * ((1 + W) * x) := by ring
    omega
  · have e : (1 + W) * (W * x + 1 + 1 + 1) = W * ((1 + W) * x + 1 + 1 + 1) + 3 := by ring
    omega
  · have e : (1 + W) * (W * x + 1 + 1 + 1) = W * ((1 + W) * x + 1 + 1 + 1) + 3 := by ring
    omega

theorem low_monoQ {r : List ℕ × List ℕ} (h : (r.1.map μ).prod = (r.2.map μ).prod) {ρ : List ℕ × List ℕ}
    (hρ : ρ ∈ monoQ r) (x : ℕ) : linVal (lM μ) lC ρ.2 x < linVal (lM μ) lC ρ.1 x := by
  simp only [monoQ, List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl
  · show linVal (lM μ) lC (r.2.map uv) x < 1 * linVal (lM μ) lC (r.1.map uv) x + 1
    rw [linVal_uv, linVal_uv, h, one_mul]
    exact Nat.lt_succ_self _
  · show linVal (lM μ) lC (r.1.map uv) x < 1 * linVal (lM μ) lC (r.2.map uv) x + 1
    rw [linVal_uv, linVal_uv, h, one_mul]
    exact Nat.lt_succ_self _

/-- Linear functions over the natural numbers orient the system if and only if the equations have a
solution in positive numbers. The first statement admits leading coefficients zero, and the second one
demands positive leading coefficients. -/
theorem linSys_iff (E : Eqs) :
    ((∃ m c : ℕ → ℕ, ∀ ρ ∈ linSys E, ∀ x, linVal m c ρ.2 x < linVal m c ρ.1 x) ↔
      ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) ∧
    (LinOriented (linSys E) ↔ ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) := by
  have back : (∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) → LinOriented (linSys E) := by
    rintro ⟨μ, hμ, h1, h2⟩
    refine ⟨lM μ, lC, lM_pos hμ, fun ρ hρ x => ?_⟩
    rcases cases_linSys hρ with h | h | ⟨r, hr, h⟩ | ⟨r, hr, h⟩
    · exact low_few hμ (Or.inl h) x
    · exact low_few hμ (Or.inr h) x
    · exact low_plusQ (h1 r hr) h x
    · exact low_monoQ (h2 r hr) h x
  refine ⟨⟨?_, fun h => ?_⟩, ⟨?_, back⟩⟩
  · rintro ⟨m, c, h⟩
    exact solves_of_linear h
  · obtain ⟨m, c, _, h1⟩ := back h
    exact ⟨m, c, h1⟩
  · rintro ⟨m, c, _, h⟩
    exact solves_of_linear h

/-! ## Termination -/

theorem quiet {w : List ℕ} (h : ∀ a ∈ w, a ≠ 4 ∧ a ≠ 5 ∧ a ≠ 6) :
    cnt (wt 5) w = 0 ∧ cnt (wt 6) w = 0 ∧ pot w = 0 := by
  have h4 : cnt (wt 4) w = 0 := cnt_zero fun a ha => if_neg (h a ha).1
  have h5 : cnt (wt 5) w = 0 := cnt_zero fun a ha => if_neg (h a ha).2.1
  have h6 : cnt (wt 6) w = 0 := cnt_zero fun a ha => if_neg (h a ha).2.2
  refine ⟨h5, h6, ?_⟩
  unfold pot
  rw [h4, invs_zero (f := wt 5) (g := wt 6) fun a ha => if_neg (h a ha).2.1]

theorem quiet_uv (w : List ℕ) : ∀ a ∈ w.map uv, a ≠ 4 ∧ a ≠ 5 ∧ a ≠ 6 := fun a ha => by
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 ha
  unfold uv
  omega

/-- The system terminates if the equations `y = 1 + w` alone have a solution in positive numbers. -/
theorem linSys_terminates (hμ : ∀ k, 1 ≤ μ k) (h : ∀ r ∈ E.1, μ r.1 = 1 + (r.2.map μ).prod) :
    StrTerminates (linSys E) := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·))
    fun w : List ℕ => (pot w, linVal (lM μ) lC w 0)) ?_
    (InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt))
  intro v u hvu
  obtain ⟨x, y, ρ, hρ, rfl, rfl⟩ := hvu
  show Prod.Lex (· < ·) (· < ·) (pot (x ++ (ρ.2 ++ y)), linVal (lM μ) lC (x ++ (ρ.2 ++ y)) 0)
    (pot (x ++ (ρ.1 ++ y)), linVal (lM μ) lC (x ++ (ρ.1 ++ y)) 0)
  rw [Prod.lex_def]
  have low : (∀ x, linVal (lM μ) lC ρ.2 x < linVal (lM μ) lC ρ.1 x) → cnt (wt 5) ρ.2 ≤ cnt (wt 5) ρ.1 →
      cnt (wt 6) ρ.2 ≤ cnt (wt 6) ρ.1 → pot ρ.2 ≤ pot ρ.1 →
      pot (x ++ (ρ.2 ++ y)) < pot (x ++ (ρ.1 ++ y)) ∨ pot (x ++ (ρ.2 ++ y)) = pot (x ++ (ρ.1 ++ y)) ∧
        linVal (lM μ) lC (x ++ (ρ.2 ++ y)) 0 < linVal (lM μ) lC (x ++ (ρ.1 ++ y)) 0 := by
    intro h1 h2 h3 h4
    have h5 := (pot_ctx h2 h3 x y).1 h4
    rcases Nat.lt_or_eq_of_le h5 with h6 | h6
    · exact Or.inl h6
    · refine Or.inr ⟨h6, ?_⟩
      rw [linVal_append, linVal_append, linVal_append _ _ x, linVal_append _ _ ρ.1]
      exact linVal_lt_ctx (lM_pos hμ) (h1 _) x
  rcases cases_linSys hρ with h1 | ⟨k, rfl⟩ | ⟨r, hr, h1⟩ | ⟨r, _, h1⟩
  · have h2 := low_few hμ (Or.inl h1)
    simp only [fewQ, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl
    all_goals exact low h2 (by decide) (by decide) (by decide)
  · have h2 := quiet (w := [3, uv k]) fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      unfold uv at ha
      omega
    refine low (low_few hμ (Or.inr ⟨k, rfl⟩)) ?_ ?_ ?_
    · show 0 ≤ _
      exact Nat.zero_le _
    · show 0 ≤ _
      exact Nat.zero_le _
    · show 0 ≤ _
      exact Nat.zero_le _
  · have hq : ∀ a ∈ ρ.2, a ≠ 4 ∧ a ≠ 5 ∧ a ≠ 6 := fun a ha => by
      have hu := quiet_uv r.2 a
      simp only [plusQ, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl
      all_goals
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
        unfold uv at ha hu
      · rcases ha with ha | ha
        · omega
        · exact hu ha
      · rcases ha with ha | ha
        · exact hu ha
        · omega
      · rcases ha with ha | ha | ha | ha | ha
        · omega
        · omega
        · omega
        · omega
        · exact hu ha
      · rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
        · omega
        · omega
        · omega
        · exact hu ha
        · omega
        · omega
        · omega
        · omega
    obtain ⟨q5, q6, q0⟩ := quiet hq
    exact low (low_plusQ (h r hr) h1) (by rw [q5]; exact Nat.zero_le _) (by rw [q6]; exact Nat.zero_le _)
      (by rw [q0]; exact Nat.zero_le _)
  · refine Or.inl ?_
    have key : ∀ u w : List ℕ, pot (x ++ (w.map uv ++ y)) < pot (x ++ ((4 :: u.map uv) ++ y)) := fun u w => by
      obtain ⟨a5, a6, a0⟩ := quiet (quiet_uv w)
      obtain ⟨b5, _, b0⟩ := quiet (quiet_uv u)
      refine (pot_ctx (by rw [a5]; exact Nat.zero_le _) (by rw [a6]; exact Nat.zero_le _) x y).2 ?_
      rw [a0]
      unfold pot
      rw [cnt_cons]
      show 0 < 1 + cnt (wt 4) (u.map uv) + _
      omega
    simp only [monoQ, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl
    · exact key r.1 r.2
    · exact key r.2 r.1

/-! ## The map from the equations to the system -/

theorem uv_primrec : Primrec uv := Primrec.nat_add.comp (Primrec.const 7) Primrec.id

theorem map_uv_primrec : Primrec fun w : List ℕ => w.map uv :=
  Primrec.list_map Primrec.id (uv_primrec.comp Primrec.snd).to₂

theorem monoQ_primrec : Primrec monoQ := by
  have h1 := map_uv_primrec.comp (Primrec.fst (α := List ℕ) (β := List ℕ))
  have h2 := map_uv_primrec.comp (Primrec.snd (α := List ℕ) (β := List ℕ))
  exact Primrec.list_cons.comp (Primrec.pair (Primrec.list_cons.comp (Primrec.const 4) h1) h2)
    (Primrec.list_cons.comp (Primrec.pair (Primrec.list_cons.comp (Primrec.const 4) h2) h1)
      (Primrec.const []))

theorem plusQ_primrec : Primrec plusQ := by
  have hy : Primrec fun r : ℕ × List ℕ => uv r.1 := uv_primrec.comp Primrec.fst
  have hw : Primrec fun r : ℕ × List ℕ => r.2.map uv := map_uv_primrec.comp Primrec.snd
  have c : ∀ (n : ℕ) {f : ℕ × List ℕ → List ℕ}, Primrec f → Primrec fun r => n :: f r :=
    fun n _ hf => Primrec.list_cons.comp (Primrec.const n) hf
  have hy1 : Primrec fun r : ℕ × List ℕ => [uv r.1] := Primrec.list_cons.comp hy (Primrec.const [])
  have h1 := Primrec.pair (c 3 (Primrec.list_append.comp hw hy1)) (Primrec.list_cons.comp hy hw)
  have h2 := Primrec.pair (c 3 (Primrec.list_cons.comp hy hw)) (Primrec.list_append.comp hw hy1)
  have hw3 := Primrec.list_append.comp hw (c 3 (c 3 (c 3 hy1)))
  have ow := c 3 (c 3 (c 3 hw))
  have h3 := Primrec.pair (c 3 (c 3 (c 3 (c 3 hw3)))) (Primrec.list_cons.comp hy ow)
  have h4 := Primrec.pair (c 3 (Primrec.list_cons.comp hy ow)) (c 3 (c 3 (c 3 hw3)))
  exact Primrec.list_cons.comp h1 (Primrec.list_cons.comp h2 (Primrec.list_cons.comp h3
    (Primrec.list_cons.comp h4 (Primrec.const []))))

/-- The map from the equations to the system is primitive recursive. -/
theorem linSys_primrec : Primrec linSys := by
  have h1 : Primrec fun k : ℕ => (([3, uv k], []) : List ℕ × List ℕ) :=
    Primrec.pair (Primrec.list_cons.comp (Primrec.const 3)
      (Primrec.list_cons.comp uv_primrec (Primrec.const []))) (Primrec.const [])
  exact Primrec.list_append.comp (Primrec.const fewQ)
    (Primrec.list_append.comp (Primrec.list_map vars_primrec (h1.comp Primrec.snd).to₂)
      (Primrec.list_append.comp (Primrec.list_flatMap Primrec.fst (plusQ_primrec.comp Primrec.snd).to₂)
        (Primrec.list_flatMap Primrec.snd (monoQ_primrec.comp Primrec.snd).to₂)))

end System

end ObservationBoundary.Meta.MatrixTermination
