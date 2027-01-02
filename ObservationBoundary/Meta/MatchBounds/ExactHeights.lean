/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatchBounds.Lengths

set_option autoImplicit false

/-!
# The exact match heights of tile systems

A derivation with match heights puts one tile into one cell in each step. The height of the new letters is a
function of the cell: it is the least height of the cell to the left and the cell above, plus one. So it is the
size of the largest triangle of tiles that ends at this cell. The set of the cells with tiles is convex.
-/

namespace ObservationBoundary.Meta.MatchBounds
open Relation

/-- Each vertical letter of the word has the height of the cell to the left of its edge, and each horizontal
letter has the height of the cell above its edge. -/
def HeightsOf {V H : Type*} (g : ℤ → ℤ → ℕ) : ℤ → ℤ → HWord (V ⊕ H) → Prop
  | _, _, [] => True
  | a, b, (.inl _, h) :: w => h = g (a - 1) (b - 1) ∧ HeightsOf g (a - 1) b w
  | a, b, (.inr _, h) :: w => h = g (a - 1) b ∧ HeightsOf g a (b + 1) w

section Heights

variable {V H : Type*}

theorem heightsOf_append {g : ℤ → ℤ → ℕ} (u v : HWord (V ⊕ H)) : ∀ a b : ℤ,
    HeightsOf g a b (u ++ v) ↔ HeightsOf g a b u ∧ HeightsOf g (stop a b u).1 (stop a b u).2 v := by
  induction u with
  | nil => intro a b; simp [HeightsOf, stop]
  | cons z u ih =>
    intro a b
    obtain ⟨c | c, h⟩ := z
    · simp only [List.cons_append, HeightsOf, stop, ih, and_assoc]
    · simp only [List.cons_append, HeightsOf, stop, ih, and_assoc]

theorem heightsOf_start (w : List (V ⊕ H)) : ∀ a b : ℤ, HeightsOf (fun _ _ => 0) a b (start w) := by
  induction w with
  | nil => intro a b; trivial
  | cons z w ih =>
    intro a b
    obtain c | c := z
    · exact ⟨rfl, ih _ _⟩
    · exact ⟨rfl, ih _ _⟩

/-- The heights of a path depend on the cells below its end point and on the cells to the left of it. -/
theorem HeightsOf.congr_before {g g' : ℤ → ℤ → ℕ} (w : HWord (V ⊕ H)) : ∀ a b : ℤ,
    (∀ c d, (stop a b w).1 ≤ c ∨ d < (stop a b w).2 → g' c d = g c d) → HeightsOf g a b w →
      HeightsOf g' a b w := by
  induction w with
  | nil => intro a b _ _; trivial
  | cons z w ih =>
    intro a b e h
    obtain ⟨c | c, k⟩ := z
    · have s := stop_mono w (a - 1) b
      exact ⟨h.1.trans (e _ _ (Or.inl s.1)).symm, ih _ _ e h.2⟩
    · have s := stop_mono w a (b + 1)
      exact ⟨h.1.trans (e _ _ (Or.inr (lt_of_lt_of_le (lt_add_one b) s.2))).symm, ih _ _ e h.2⟩

/-- The heights of a path depend on the cells above its first point and on the cells to the right of it. -/
theorem HeightsOf.congr_after {g g' : ℤ → ℤ → ℕ} (w : HWord (V ⊕ H)) : ∀ a b : ℤ,
    (∀ c d, c < a ∨ b ≤ d → g' c d = g c d) → HeightsOf g a b w → HeightsOf g' a b w := by
  induction w with
  | nil => intro a b _ _; trivial
  | cons z w ih =>
    intro a b e h
    obtain ⟨c | c, k⟩ := z
    · exact ⟨h.1.trans (e _ _ (Or.inl (by omega))).symm, ih _ _ (fun c d hcd => e c d (by omega)) h.2⟩
    · exact ⟨h.1.trans (e _ _ (Or.inl (by omega))).symm, ih _ _ (fun c d hcd => e c d (by omega)) h.2⟩

/-- The equations of the heights say that the height of a cell is the size of the largest filled triangle. -/
theorem le_height_iff_filled {F : ℤ → ℤ → Option (Tile V H)} {g : ℤ → ℤ → ℕ}
    (h0 : ∀ i j, F i j = none → g i j = 0)
    (h1 : ∀ i j, F i j ≠ none → g i j = 1 + min (g i (j - 1)) (g (i - 1) j)) :
    ∀ m i j, m ≤ g i j ↔ Filled F i j m := by
  intro m
  induction m with
  | zero => exact fun i j => ⟨fun _ x y h => by omega, fun _ => Nat.zero_le _⟩
  | succ m ih =>
    intro i j
    by_cases hF : F i j = none
    · rw [h0 i j hF]
      refine ⟨fun h => by omega, fun h => ?_⟩
      obtain ⟨t, ht⟩ := h 0 0 (by omega)
      simp [hF] at ht
    · rw [h1 i j hF]
      have left := ih i (j - 1)
      have above := ih (i - 1) j
      constructor
      · intro h x y hxy
        obtain _ | y := y
        · obtain _ | x := x
          · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hF
            exact ⟨t, by simpa using ht⟩
          · have := above.1 (by omega) x 0 (by omega)
            rwa [show i - ((x + 1 : ℕ) : ℤ) = i - 1 - x by push_cast; ring]
        · have := left.1 (by omega) x y (by omega)
          rwa [show j - ((y + 1 : ℕ) : ℤ) = j - 1 - y by push_cast; ring]
      · intro h
        have a := left.2 fun x y hxy => by
          have := h x (y + 1) (by omega)
          rwa [show j - ((y + 1 : ℕ) : ℤ) = j - 1 - y by push_cast; ring] at this
        have b := above.2 fun x y hxy => by
          have := h (x + 1) y (by omega)
          rwa [show i - ((x + 1 : ℕ) : ℤ) = i - 1 - x by push_cast; ring] at this
        omega

/-- The heights of the cells extend by one cell in each step. -/
theorem exists_height_equations {W : Set (Tile V H)} {w : List (V ⊕ H)} {v : HWord (V ⊕ H)}
    (h : ReflTransGen (MStep (TileRule W)) (start w) v) :
    ∃ (F : ℤ → ℤ → Option (Tile V H)) (g : ℤ → ℤ → ℕ), Record W w (v.map Prod.fst) F ∧
      (∀ i j, F i j = none → g i j = 0) ∧
      (∀ i j, F i j ≠ none → g i j = 1 + min (g i (j - 1)) (g (i - 1) j)) ∧ HeightsOf g 0 0 v := by
  induction h with
  | refl =>
    have e : (start w).map Prod.fst = w := by simp [start, Function.comp_def]
    rw [e]
    exact ⟨_, fun _ _ => 0, Record.refl W w, fun _ _ _ => rfl, fun _ _ h => absurd rfl h, heightsOf_start w 0 0⟩
  | tail _ st ih =>
    obtain ⟨F, g, hF, h0, h1, hg⟩ := ih
    obtain ⟨⟨t, ht⟩, x, u, y, letters, m, mem, least⟩ := st
    obtain ⟨p, q, rfl⟩ : ∃ p q, u = [(Sum.inl t.west, p), (Sum.inr t.north, q)] := by
      match u, letters with
      | [(c1, p), (c2, q)], h =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
        exact ⟨p, q, by rw [h.1, h.2]⟩
    have hm : m = min p q := by
      have a := least p (by simp)
      have b := least q (by simp)
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
      omega
    simp only [List.map_append, List.map_cons, List.map_nil] at hF
    set i : ℤ := 0 - rise (x.map Prod.fst) - 1 with hi
    set j : ℤ := 0 + across (x.map Prod.fst) with hj
    -- the cells to the right of the new cell and below it are free
    obtain ⟨right, down⟩ : (∀ d, j ≤ d → F i d = none) ∧ ∀ c, i ≤ c → F c j = none := by
      have hfit := hF.fits
      have e : start (x.map Prod.fst ++ [.inl t.west, .inr t.north] ++ y.map Prod.fst) =
          start (x.map Prod.fst) ++ ([(.inl t.west, 0), (.inr t.north, 0)] ++ start (y.map Prod.fst)) := by
        simp [start]
      rw [e, fits_append, stop_start] at hfit
      obtain ⟨-, ⟨-, -, right⟩, ⟨-, -, down⟩, -⟩ := hfit
      exact ⟨right, down⟩
    let g' : ℤ → ℤ → ℕ := fun c d => if c = i ∧ d = j then m + 1 else g c d
    have new : g' i j = m + 1 := if_pos ⟨rfl, rfl⟩
    have old : ∀ c d, ¬ (c = i ∧ d = j) → g' c d = g c d := fun c d h => if_neg h
    rw [List.append_assoc, heightsOf_append, stop_eq] at hg
    obtain ⟨g1, g2, g3, g4⟩ := hg
    have word : (x ++ ([Sum.inr t.south, Sum.inl t.east].map fun a => (a, m + 1)) ++ y).map Prod.fst =
        x.map Prod.fst ++ [.inr t.south, .inl t.east] ++ y.map Prod.fst := by simp
    refine ⟨put F i j t, g', by rw [word]; exact hF.step ht, ?_, ?_, ?_⟩
    · intro c d hcd
      by_cases e : c = i ∧ d = j
      · rw [e.1, e.2, put_same] at hcd
        simp at hcd
      · rw [put, if_neg e] at hcd
        rw [old c d e, h0 c d hcd]
    · intro c d hcd
      by_cases e : c = i ∧ d = j
      · obtain ⟨rfl, rfl⟩ := e
        rw [new, old _ _ (by omega), old _ _ (by omega)]
        change p = g i (j - 1) at g2
        change q = g (i - 1) j at g3
        omega
      · rw [put, if_neg e] at hcd
        have e1 : ¬ (c = i ∧ d - 1 = j) := by
          rintro ⟨rfl, hd⟩
          exact hcd (right d (by omega))
        have e2 : ¬ (c - 1 = i ∧ d = j) := by
          rintro ⟨hc, rfl⟩
          exact hcd (down c (by omega))
        rw [old _ _ e, old _ _ e1, old _ _ e2]
        exact h1 c d hcd
    · rw [List.append_assoc, heightsOf_append, stop_eq]
      refine ⟨HeightsOf.congr_before x 0 0 (fun c d hcd => old c d ?_) g1, new.symm, ?_,
        HeightsOf.congr_after y _ _ (fun c d hcd => old c d ?_) g4⟩
      · rw [stop_eq] at hcd
        simp only at hcd
        omega
      · change m + 1 = g' i (j + 1 - 1)
        rw [add_sub_cancel_right, new]
      · omega

/-- Each derivation with match heights gives a partial tiling with a height for each cell. The height of a cell
with a tile is the least height of the two cells to the left and above plus one. It is at least `m` exactly if
the triangle of size `m` at this cell is filled. -/
theorem exists_heights {V H : Type*} {W : Set (Tile V H)} {w : List (V ⊕ H)} {v : HWord (V ⊕ H)}
    (h : ReflTransGen (MStep (TileRule W)) (start w) v) :
    ∃ (F : ℤ → ℤ → Option (Tile V H)) (g : ℤ → ℤ → ℕ), Record W w (v.map Prod.fst) F ∧
      (∀ i j, F i j = none → g i j = 0) ∧
      (∀ i j, F i j ≠ none → g i j = 1 + min (g i (j - 1)) (g (i - 1) j)) ∧
      (∀ i j m, m ≤ g i j ↔ Filled F i j m) ∧ HeightsOf g 0 0 v := by
  obtain ⟨F, g, hF, h0, h1, hg⟩ := exists_height_equations h
  exact ⟨F, g, hF, h0, h1, fun i j m => le_height_iff_filled h0 h1 m i j, hg⟩

/-- The cells with steps between two cells with steps are cells with steps. -/
theorem Record.convex {V H : Type*} {W : Set (Tile V H)} {u v : List (V ⊕ H)}
    {F : ℤ → ℤ → Option (Tile V H)} (hF : Record W u v F) {i j : ℤ} {a b : ℕ} (h1 : F i j ≠ none)
    (h2 : F (i - a) (j - b) ≠ none) {x y : ℕ} (hx : x ≤ a) (hy : y ≤ b) : F (i - x) (j - y) ≠ none := by
  obtain ⟨c1, c2⟩ := (hF.cells _ _).1 h1
  obtain ⟨b1, -⟩ := (hF.cells _ _).1 h2
  have d1 := under_box u c1
  simp only at d1
  have e1 := hF.across_eq
  exact (hF.cells _ _).2 ⟨under_closed u b1 (by omega) (by omega) (by omega) (by omega),
    fun hv => c2 (under_closed v hv (by omega) (by omega) (by omega) (by omega))⟩

end Heights

end ObservationBoundary.Meta.MatchBounds
