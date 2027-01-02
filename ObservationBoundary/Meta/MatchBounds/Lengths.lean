/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatchBounds.WordSteps

set_option autoImplicit false

namespace ObservationBoundary.Meta.MatchBounds
open Relation
variable {V H : Type*}

/-!
# Lengths of derivations and change heights of tile systems

A word over the colors of a tile set is a path in the grid. The set `under a b w` contains the cells between
the path `w` from the point `(a, b)` and the lower right corner of its bounding box. A step removes one cell
from this set, so the steps of a derivation from `w` to `v` are the cells in the difference of the two sets.
The tiles of the steps form a tiling of this difference, and it contains each rectangle between two of its
cells. This gives the bounds on the lengths of derivations and on the change heights. The derivation that
fills a rectangle row by row gives the lower bounds.
-/

section Cells

/-- The number of horizontal letters. -/
def across : List (V ⊕ H) → ℕ
  | [] => 0
  | .inl _ :: w => across w
  | .inr _ :: w => across w + 1

/-- The number of vertical letters. -/
def rise : List (V ⊕ H) → ℕ
  | [] => 0
  | .inl _ :: w => rise w + 1
  | .inr _ :: w => rise w

theorem rise_add_across (w : List (V ⊕ H)) : rise w + across w = w.length := by
  induction w with
  | nil => rfl
  | cons z w ih => obtain c | c := z <;> simp only [rise, across, List.length_cons] <;> omega

theorem across_append (u v : List (V ⊕ H)) : across (u ++ v) = across u + across v := by
  induction u with
  | nil => simp [across]
  | cons z u ih =>
    obtain c | c := z
    · exact ih
    · simp only [List.cons_append, across, ih]
      omega

theorem rise_append (u v : List (V ⊕ H)) : rise (u ++ v) = rise u + rise v := by
  induction u with
  | nil => simp [rise]
  | cons z u ih =>
    obtain c | c := z
    · simp only [List.cons_append, rise, ih]
      omega
    · exact ih

/-- The cells to the lower right of the path `w` from the point `(a, b)`, inside its bounding box. -/
def under : ℤ → ℤ → List (V ⊕ H) → Finset (ℤ × ℤ)
  | _, _, [] => ∅
  | a, b, .inl _ :: w => (Finset.Ico b (b + across w)).map ⟨fun j => (a - 1, j), fun i j h => by simpa using h⟩ ∪
      under (a - 1) b w
  | a, b, .inr _ :: w => under a (b + 1) w

theorem mem_under_inl {a b : ℤ} {c : V} {w : List (V ⊕ H)} {p : ℤ × ℤ} :
    p ∈ under a b (.inl c :: w) ↔ (p.1 = a - 1 ∧ b ≤ p.2 ∧ p.2 < b + across w) ∨ p ∈ under (a - 1) b w := by
  simp only [under, Finset.mem_union, Finset.mem_map, Finset.mem_Ico, Function.Embedding.coeFn_mk]
  constructor
  · rintro (⟨j, hj, rfl⟩ | h)
    · exact Or.inl ⟨rfl, hj⟩
    · exact Or.inr h
  · rintro (⟨h1, h2⟩ | h)
    · exact Or.inl ⟨p.2, h2, by rw [← h1]⟩
    · exact Or.inr h

/-- The cells lie in the bounding box. -/
theorem under_box (w : List (V ⊕ H)) : ∀ {a b : ℤ} {p : ℤ × ℤ}, p ∈ under a b w →
    a - rise w ≤ p.1 ∧ p.1 < a ∧ b ≤ p.2 ∧ p.2 < b + across w := by
  induction w with
  | nil => intro a b p h; simp [under] at h
  | cons z w ih =>
    intro a b p h
    obtain c | c := z
    · rcases mem_under_inl.1 h with ⟨h1, h2, h3⟩ | h
      · simp only [rise, across]
        push_cast
        omega
      · obtain ⟨h1, h2, h3, h4⟩ := ih h
        simp only [rise, across]
        push_cast
        omega
    · obtain ⟨h1, h2, h3, h4⟩ := ih (show p ∈ under a (b + 1) w from h)
      simp only [rise, across]
      push_cast
      omega

/-- With a cell the set contains all cells to the lower right of it in the bounding box. -/
theorem under_closed (w : List (V ⊕ H)) : ∀ {a b i j i' j' : ℤ}, (i, j) ∈ under a b w → i ≤ i' → i' < a →
    j ≤ j' → j' < b + across w → (i', j') ∈ under a b w := by
  induction w with
  | nil => intro a b i j i' j' h; simp [under] at h
  | cons z w ih =>
    intro a b i j i' j' h h1 h2 h3 h4
    obtain c | c := z
    · simp only [across] at h4
      rw [mem_under_inl] at h ⊢
      simp only at h ⊢
      rcases h with ⟨e, e1, e2⟩ | h
      · exact Or.inl ⟨by omega, by omega, h4⟩
      · obtain ⟨b1, b2, b3, b4⟩ := under_box w h
        simp only at b1 b2 b3 b4
        rcases eq_or_lt_of_le (Int.le_sub_one_of_lt h2) with e | hlt
        · exact Or.inl ⟨e, by omega, h4⟩
        · exact Or.inr (ih h h1 hlt h3 h4)
    · simp only [across] at h4
      push_cast at h4
      exact ih (show (i, j) ∈ under a (b + 1) w from h) h1 h2 h3 (by omega)

theorem under_append (u v : List (V ⊕ H)) : ∀ a b : ℤ, ∀ p : ℤ × ℤ, p ∈ under a b (u ++ v) ↔
    p ∈ under a b u ∨ p ∈ under (a - rise u) (b + across u) v ∨
      (a - rise u ≤ p.1 ∧ p.1 < a ∧ b + across u ≤ p.2 ∧ p.2 < b + across u + across v) := by
  induction u with
  | nil =>
    intro a b p
    simp only [List.nil_append, under, rise, across, Finset.notMem_empty, false_or, Nat.cast_zero, sub_zero,
      add_zero]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · omega
  | cons z u ih =>
    intro a b p
    obtain c | c := z
    · rw [List.cons_append, mem_under_inl, mem_under_inl, ih, across_append]
      simp only [rise, across]
      push_cast
      rw [show a - ((rise u : ℤ) + 1) = a - 1 - rise u by ring]
      constructor
      · rintro (⟨h1, h2, h3⟩ | h | h | h)
        · by_cases h4 : p.2 < b + across u
          · exact Or.inl (Or.inl ⟨h1, h2, h4⟩)
          · exact Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)
      · rintro ((⟨h1, h2, h3⟩ | h) | h | ⟨h1, h2, h3, h4⟩)
        · exact Or.inl ⟨h1, h2, by omega⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · by_cases h5 : p.1 = a - 1
          · exact Or.inl ⟨h5, by omega, by omega⟩
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))
    · rw [List.cons_append]
      have e := ih a (b + 1) p
      simp only [rise, across]
      push_cast
      rw [show b + ((across u : ℤ) + 1) = b + 1 + across u by ring]
      exact e

/-- The size of the set is at most the product of the numbers of vertical and horizontal letters. -/
theorem card_under_le (w : List (V ⊕ H)) (a b : ℤ) : (under a b w).card ≤ rise w * across w := by
  have h : under a b w ⊆ Finset.Ico (a - rise w) a ×ˢ Finset.Ico b (b + across w) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := under_box w hp
    exact Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, Finset.mem_Ico.2 ⟨h3, h4⟩⟩
  refine (Finset.card_le_card h).trans ?_
  rw [Finset.card_product, Int.card_Ico, Int.card_Ico]
  simp

/-- A step removes the cell to the lower right of the corner, and no other cell. -/
theorem under_step (x y : List (V ⊕ H)) (a b : ℤ) (c c' : V) (d d' : H) :
    under a b (x ++ [.inl c, .inr d] ++ y) =
        insert (a - rise x - 1, b + across x) (under a b (x ++ [.inr d', .inl c'] ++ y)) ∧
      (a - rise x - 1, b + across x) ∉ under a b (x ++ [.inr d', .inl c'] ++ y) := by
  have key : ∀ p : ℤ × ℤ, (p ∈ under a b (x ++ [.inl c, .inr d] ++ y) ↔
      p = (a - rise x - 1, b + across x) ∨ p ∈ under a b (x ++ [.inr d', .inl c'] ++ y)) ∧
      (p = (a - rise x - 1, b + across x) → p ∉ under a b (x ++ [.inr d', .inl c'] ++ y)) := by
    intro p
    have hb := @under_box V H x a b p
    have hy := @under_box V H y (a - rise x - 1) (b + across x + 1) p
    simp only [List.append_assoc, List.cons_append, List.nil_append, under_append, mem_under_inl, across]
    have e1 : p ∈ under (a - rise x) (b + across x) (Sum.inr d' :: Sum.inl c' :: y) ↔
        p ∈ under (a - rise x) (b + across x + 1) (Sum.inl c' :: y : List (V ⊕ H)) := Iff.rfl
    have e2 : p ∈ under (a - rise x - 1) (b + across x) (Sum.inr d :: y) ↔
        p ∈ under (a - rise x - 1) (b + across x + 1) (y : List (V ⊕ H)) := Iff.rfl
    rw [e1, e2, mem_under_inl]
    obtain ⟨p1, p2⟩ := p
    simp only [Prod.mk.injEq] at hb hy ⊢
    push_cast
    constructor
    · constructor
      · rintro (h | (⟨h1, h2, h3⟩ | h) | ⟨h1, h2, h3, h4⟩)
        · exact Or.inr (Or.inl h)
        · by_cases h4 : p2 = b + across x
          · exact Or.inl ⟨h1, h4⟩
          · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨h1, by omega, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, by omega⟩))
      · rintro (⟨h1, h2⟩ | h | (⟨h1, h2, h3⟩ | h) | ⟨h1, h2, h3, h4⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨h1, by omega, by omega⟩))
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl ⟨h1, by omega, by omega⟩))
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr ⟨h1, h2, h3, by omega⟩)
    · rintro ⟨h1, h2⟩ (h | (⟨h3, h4, h5⟩ | h) | ⟨h3, h4, h5, h6⟩)
      · have := hb h; omega
      · omega
      · have := hy h; omega
      · omega
  refine ⟨Finset.ext fun p => by rw [Finset.mem_insert]; exact (key p).1, (key _).2 rfl⟩

theorem stop_start (w : List (V ⊕ H)) : ∀ a b : ℤ, stop a b (start w) = (a - rise w, b + across w) := by
  induction w with
  | nil => intro a b; simp [start, stop, rise, across]
  | cons z w ih =>
    intro a b
    have e : start (z :: w) = (z, 0) :: start w := rfl
    obtain c | c := z
    · rw [e]
      simp only [stop, ih, rise, across, Prod.mk.injEq, and_true]
      push_cast
      ring
    · rw [e]
      simp only [stop, ih, rise, across, Prod.mk.injEq, true_and]
      push_cast
      ring

/-- Heights play no role for the record, so all heights are zero. -/
theorem fits_zero {F : ℤ → ℤ → Option (Tile V H)} (w : HWord (V ⊕ H)) : ∀ a b : ℤ, Fits F a b w →
    Fits F a b (start (w.map Prod.fst)) := by
  induction w with
  | nil => intro a b _; trivial
  | cons z w ih =>
    intro a b h
    obtain ⟨c | c, k⟩ := z
    · exact ⟨⟨h.1.1, by intro x y hxy; omega, h.1.2.2⟩, ih _ _ h.2⟩
    · exact ⟨⟨h.1.1, by intro x y hxy; omega, h.1.2.2⟩, ih _ _ h.2⟩

/-- The cells with tiles are the cells between the paths `u` and `v`, the tiles match, and the colors of the
path `v` are the colors of the tiles behind it. -/
structure Record (W : Set (Tile V H)) (u v : List (V ⊕ H)) (F : ℤ → ℤ → Option (Tile V H)) : Prop where
  placed : Placed W F
  fits : Fits F 0 0 (start v)
  cells : ∀ i j, F i j ≠ none ↔ (i, j) ∈ under 0 0 u ∧ (i, j) ∉ under 0 0 v
  sub : under 0 0 v ⊆ under 0 0 u
  rise_eq : rise v = rise u
  across_eq : across v = across u

theorem Record.refl (W : Set (Tile V H)) (w : List (V ⊕ H)) : Record W w w fun _ _ => none :=
  ⟨⟨by simp, by simp, by simp⟩, fits_start w 0 0, by simp, Finset.Subset.refl _, rfl, rfl⟩

/-- A step adds its tile to the record. -/
theorem Record.step {W : Set (Tile V H)} {u x y : List (V ⊕ H)} {F : ℤ → ℤ → Option (Tile V H)} {t : Tile V H}
    (ht : t ∈ W) (hF : Record W u (x ++ [.inl t.west, .inr t.north] ++ y) F) :
    Record W u (x ++ [.inr t.south, .inl t.east] ++ y) (put F (0 - rise x - 1) (0 + across x) t) := by
  obtain ⟨hs, hn⟩ := under_step x y 0 0 t.west t.east t.north t.south
  have e : start (x ++ [.inl t.west, .inr t.north] ++ y) =
      start x ++ [(.inl t.west, 0), (.inr t.north, 0)] ++ start y := by simp [start]
  have hfit := hF.fits
  rw [e] at hfit
  obtain ⟨h1, h2⟩ := fits_put hF.placed ht (le_refl 0) (le_refl 0) hfit
  rw [stop_start] at h1 h2
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 := fits_zero _ _ _ h2
    have e' : (start x ++ ([Sum.inr t.south, Sum.inl t.east].map fun a => (a, 0 + 1)) ++ start y).map Prod.fst =
        x ++ [.inr t.south, .inl t.east] ++ y := by
      simp [start, List.map_map, Function.comp_def]
    rwa [e'] at h3
  · intro i j
    have hc := hF.cells i j
    rw [hs, Finset.mem_insert, not_or] at hc
    by_cases e : i = 0 - rise x - 1 ∧ j = 0 + across x
    · obtain ⟨rfl, rfl⟩ := e
      rw [put_same]
      exact ⟨fun _ => ⟨hF.sub (by rw [hs]; exact Finset.mem_insert_self _ _), hn⟩, fun _ => by simp⟩
    · rw [put, if_neg e, hc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun h' => e (Prod.mk.injEq _ _ _ _ ▸ h'), h.2⟩⟩
  · exact fun p hp => hF.sub (by rw [hs]; exact Finset.mem_insert_of_mem hp)
  · have h3 := hF.rise_eq
    simp only [rise_append, rise] at h3 ⊢
    omega
  · have h3 := hF.across_eq
    simp only [across_append, across] at h3 ⊢
    omega

/-- Every derivation has a record, and the number of its steps is the number of removed cells. -/
theorem Derives.record {W : Set (Tile V H)} {k : ℕ} {w v : List (V ⊕ H)} (h : Derives (TileRule W) k w v) :
    ∃ F, Record W w v F ∧ k + (under 0 0 v).card = (under 0 0 w).card := by
  induction h with
  | refl w => exact ⟨_, Record.refl W w, by simp⟩
  | tail _ st ih =>
    obtain ⟨F, hF, hk⟩ := ih
    obtain ⟨⟨t, ht⟩, x, y⟩ := st
    refine ⟨_, hF.step ht, ?_⟩
    obtain ⟨hs, hn⟩ := under_step x y 0 0 t.west t.east t.north t.south
    rw [hs, Finset.card_insert_of_notMem hn] at hk
    omega

/-- Placed tiles on a translate of `S` give a tiling of `S`. -/
theorem Placed.tiles {W : Set (Tile V H)} {F : ℤ → ℤ → Option (Tile V H)} (hF : Placed W F) {S : Set (ℤ × ℤ)}
    {i j : ℤ} (t0 : Tile V H) (h : ∀ c d : ℤ, (c, d) ∈ S → F (i + c) (j + d) ≠ none) : Tiles W S := by
  have key : ∀ c d : ℤ, (c, d) ∈ S → F (i + c) (j + d) = some ((F (i + c) (j + d)).getD t0) := by
    intro c d hcd
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (h c d hcd)
    rw [ht]
    rfl
  refine ⟨fun c d => (F (i + c) (j + d)).getD t0, fun c d h => hF.mem _ _ _ (key c d h), ?_, ?_⟩
  · intro c d h h'
    have e := key c (d + 1) h'
    rw [← add_assoc] at e
    have := hF.row _ _ _ _ (key c d h) e
    simpa only [add_assoc] using this
  · intro c d h h'
    have e := key (c + 1) d h'
    rw [← add_assoc] at e
    have := hF.col _ _ _ _ (key c d h) e
    simpa only [add_assoc] using this

/-- Two cells with steps on a diagonal span a tiled square. -/
theorem Record.square {W : Set (Tile V H)} {u v : List (V ⊕ H)} {F : ℤ → ℤ → Option (Tile V H)}
    (hF : Record W u v F) {i j : ℤ} {m : ℕ} (h1 : F i j ≠ none) (h2 : F (i + m) (j + m) ≠ none) :
    Tiles W (square (m + 1)) := by
  obtain ⟨t0, -⟩ := Option.ne_none_iff_exists'.1 h1
  refine hF.placed.tiles (i := i) (j := j) t0 ?_
  rintro c d ⟨a1, a2, a3, a4⟩
  simp only at a1 a2 a3 a4
  push_cast at a2 a4
  obtain ⟨b1, -⟩ := (hF.cells _ _).1 h1
  obtain ⟨c1, c2⟩ := (hF.cells _ _).1 h2
  have d1 := under_box u c1
  simp only at d1
  have e1 := hF.across_eq
  exact (hF.cells _ _).2 ⟨under_closed u b1 (by omega) (by omega) (by omega) (by omega),
    fun hv => c2 (under_closed v hv (by omega) (by omega) (by omega) (by omega))⟩

end Cells

section Lengths

/-- A derivation from a word of length `n` has at most `n ^ 2 / 4` steps. -/
theorem derives_le_quarter {W : Set (Tile V H)} {k : ℕ} {w v : List (V ⊕ H)}
    (h : Derives (TileRule W) k w v) : k ≤ w.length ^ 2 / 4 := by
  obtain ⟨F, -, hk⟩ := h.record
  have h1 := card_under_le w 0 0
  have h2 := four_mul_le_sq_add (rise w) (across w)
  rw [rise_add_across] at h2
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  nlinarith

/-- If the tiles tile no square of size `s + 1`, a derivation from a word of length `n` has at most
`s (n - 1)` steps. -/
theorem derives_le_linear {W : Set (Tile V H)} {s : ℕ} (hs : ¬ Tiles W (square (s + 1)))
    {k : ℕ} {w v : List (V ⊕ H)} (h : Derives (TileRule W) k w v) : k ≤ s * (w.length - 1) := by
  classical
  obtain ⟨F, hF, hk⟩ := h.record
  have e : k = (under 0 0 w \ under 0 0 v).card := by
    have := Finset.card_sdiff_add_card_eq_card hF.sub
    omega
  have hmaps : ∀ p ∈ under 0 0 w \ under 0 0 v, p.2 - p.1 ∈ Finset.Ico (1 : ℤ) (w.length : ℤ) := by
    intro p hp
    have hb := under_box w (Finset.mem_sdiff.1 hp).1
    have hl := rise_add_across w
    rw [Finset.mem_Ico]
    omega
  have hcard : (Finset.Ico (1 : ℤ) (w.length : ℤ)).card = w.length - 1 := by
    rw [Int.card_Ico]
    omega
  rw [e, ← hcard]
  refine Finset.card_le_mul_card_image_of_maps_to hmaps s fun c _ => ?_
  by_contra hlt
  rw [not_le] at hlt
  set T := (under 0 0 w \ under 0 0 v).filter fun p => p.2 - p.1 = c with hT
  have mem : ∀ p ∈ T, F p.1 p.2 ≠ none ∧ p.2 - p.1 = c := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    exact ⟨(hF.cells _ _).2 (Finset.mem_sdiff.1 h1), h2⟩
  have hinj : (T.image Prod.fst).card = T.card := by
    refine Finset.card_image_of_injOn ?_
    intro p hp q hq hpq
    have h1 := (mem p hp).2
    have h2 := (mem q hq).2
    exact Prod.ext hpq (by omega)
  have hne : (T.image Prod.fst).Nonempty := Finset.card_pos.1 (by omega)
  have hsub : T.image Prod.fst ⊆ Finset.Icc ((T.image Prod.fst).min' hne) ((T.image Prod.fst).max' hne) :=
    fun x hx => Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
  have hle := Finset.card_le_card hsub
  rw [Int.card_Icc, hinj] at hle
  obtain ⟨p, hp, ep⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
  obtain ⟨q, hq, eq⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne)
  rw [← ep, ← eq] at hle
  obtain ⟨p1, p2⟩ := mem p hp
  obtain ⟨q1, q2⟩ := mem q hq
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q.1 = p.1 + m := ⟨(q.1 - p.1).toNat, by omega⟩
  have hq2 : q.2 = p.2 + m := by omega
  rw [hm, hq2] at q1
  refine hs ((hF.square p1 q1).mono ?_)
  rintro ⟨i, j⟩ ⟨a1, a2, a3, a4⟩
  simp only at a1 a2 a3 a4
  refine ⟨a1, ?_, a3, ?_⟩ <;> simp only <;> push_cast at a2 a4 ⊢ <;> omega

theorem Derives.trans {α : Type*} {R : List α → List α → Prop} {k l : ℕ} {u v w : List α}
    (h : Derives R k u v) (h' : Derives R l v w) : Derives R (k + l) u w := by
  induction h' with
  | refl => exact h
  | tail _ st ih => exact (ih h).tail st

theorem Derives.context {α : Type*} {R : List α → List α → Prop} {k : ℕ} {u v : List α} (h : Derives R k u v)
    (x y : List α) : Derives R k (x ++ u ++ y) (x ++ v ++ y) := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih =>
    refine ih.tail ?_
    obtain ⟨rule, a, b⟩ := st
    have := Step.mk rule (x ++ a) (b ++ y)
    simpa only [List.append_assoc] using this

/-- Derivations pass through every renaming of the letters. -/
theorem Derives.map {α β : Type*} {R : List α → List α → Prop} {S : List β → List β → Prop} (σ : α → β)
    (h : ∀ l r, R l r → S (l.map σ) (r.map σ)) {k : ℕ} {u v : List α} (hd : Derives R k u v) :
    Derives S k (u.map σ) (v.map σ) := by
  induction hd with
  | refl => exact .refl _
  | tail _ st ih =>
    refine ih.tail ?_
    obtain ⟨rule, a, b⟩ := st
    simpa only [List.map_append] using Step.mk (h _ _ rule) (a.map σ) (b.map σ)

/-- The vertical edges of the rows `r - 1, …, 0` in the column `j`, from below. -/
def edgeCol {T : Type*} (A : ℕ → ℕ → T) (r j : ℕ) : List T := (List.range r).reverse.map fun i => A i j

/-- The horizontal edges of the columns `0, …, c - 1` above the row `i`. -/
def edgeRow {T : Type*} (B : ℕ → ℕ → T) (i c : ℕ) : List T := (List.range c).map fun j => B i j

theorem edgeCol_succ {T : Type*} (A : ℕ → ℕ → T) (r j : ℕ) : edgeCol A (r + 1) j = [A r j] ++ edgeCol A r j := by
  simp [edgeCol, List.range_succ]

theorem edgeRow_succ {T : Type*} (B : ℕ → ℕ → T) (i c : ℕ) : edgeRow B i (c + 1) = edgeRow B i c ++ [B i c] := by
  simp [edgeRow, List.range_succ]

/-- The steps in one row, from left to right. -/
theorem derives_row {T : Type*} {R : List T → List T → Prop} (A B : ℕ → ℕ → T) (i c : ℕ)
    (h : ∀ j < c, R [A i j, B i j] [B (i + 1) j, A i (j + 1)]) :
    Derives R c ([A i 0] ++ edgeRow B i c) (edgeRow B (i + 1) c ++ [A i c]) := by
  induction c with
  | zero => exact .refl _
  | succ c ih =>
    have h1 := (ih fun j hj => h j (by omega)).context [] [B i c]
    have h2 := Step.mk (h c (by omega)) (edgeRow B (i + 1) c) []
    rw [edgeRow_succ, edgeRow_succ]
    refine Derives.tail (u := edgeRow B (i + 1) c ++ [A i c, B i c] ++ []) ?_ ?_
    · simpa [List.append_assoc] using h1
    · simpa [List.append_assoc] using h2

/-- The steps in a rectangle with `r` rows and `c` columns, row by row. The letters are the edges. -/
theorem derives_rectangle {T : Type*} {R : List T → List T → Prop} (A B : ℕ → ℕ → T) (r c : ℕ)
    (h : ∀ i < r, ∀ j < c, R [A i j, B i j] [B (i + 1) j, A i (j + 1)]) :
    Derives R (r * c) (edgeCol A r 0 ++ edgeRow B 0 c) (edgeRow B r c ++ edgeCol A r c) := by
  induction r with
  | zero =>
    rw [Nat.zero_mul]
    simpa [edgeCol] using Derives.refl (R := R) (edgeRow B 0 c)
  | succ r ih =>
    have h1 := (ih fun i hi => h i (by omega)).context [A r 0] []
    have h2 := (derives_row A B r c (h r (by omega))).context [] (edgeCol A r c)
    rw [edgeCol_succ, edgeCol_succ, Nat.succ_mul]
    refine Derives.trans (v := [A r 0] ++ edgeRow B r c ++ edgeCol A r c) ?_ ?_
    · simpa [List.append_assoc] using h1
    · simpa [List.append_assoc] using h2

/-- The colors of the edges of a tiled square. -/
theorem exists_edges {W : Set (Tile V H)} {s : ℕ} (h : Tiles W (square s)) :
    ∃ (P : ℕ → ℕ → V) (Q : ℕ → ℕ → H), ∀ i < s, ∀ j < s,
      TileRule W [.inl (P i j), .inr (Q i j)] [.inr (Q (i + 1) j), .inl (P i (j + 1))] := by
  obtain ⟨f, h1, h2, h3⟩ := h
  have mem : ∀ i j : ℕ, i < s → j < s → ((i : ℤ), (j : ℤ)) ∈ square s := fun i j hi hj =>
    ⟨by simp, by simpa using hi, by simp, by simpa using hj⟩
  refine ⟨fun i j => if j = 0 then (f i 0).west else (f i ((j : ℤ) - 1)).east,
    fun i j => if i = 0 then (f 0 j).north else (f ((i : ℤ) - 1) j).south, fun i hi j hj => ?_⟩
  have e1 : (if j = 0 then (f i 0).west else (f i ((j : ℤ) - 1)).east) = (f i j).west := by
    split_ifs with h0
    · subst h0; rfl
    · have m1 := mem i (j - 1) hi (by omega)
      have m2 := mem i j hi hj
      have c : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
      rw [c] at m1
      have := h2 i ((j : ℤ) - 1) m1 (by rwa [sub_add_cancel])
      rwa [sub_add_cancel] at this
  have e2 : (if i = 0 then (f 0 j).north else (f ((i : ℤ) - 1) j).south) = (f i j).north := by
    split_ifs with h0
    · subst h0; rfl
    · have m1 := mem (i - 1) j (by omega) hj
      have m2 := mem i j hi hj
      have c : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
      rw [c] at m1
      have := h3 ((i : ℤ) - 1) j m1 (by rwa [sub_add_cancel])
      rwa [sub_add_cancel] at this
  simp only [e1, e2, Nat.succ_ne_zero, if_false, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  exact TileRule.mk (f i j) (h1 _ _ (mem i j hi hj))

/-- If the tiles tile all squares, some derivation from a word of length `n` has `n ^ 2 / 4` steps. -/
theorem exists_derives_quarter {W : Set (Tile V H)} (hW : ∀ s, Tiles W (square s)) (n : ℕ) :
    ∃ w v : List (V ⊕ H), w.length = n ∧ Derives (TileRule W) (n ^ 2 / 4) w v := by
  obtain ⟨P, Q, h⟩ := exists_edges (hW n)
  have h1 := derives_rectangle (fun i j => (Sum.inl (P i j) : V ⊕ H)) (fun i j => Sum.inr (Q i j)) (n / 2)
    (n - n / 2) fun i hi j hj => h i (by omega) j (by omega)
  have e : n / 2 * (n - n / 2) = n ^ 2 / 4 := by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [show 2 * m / 2 = m by omega, show 2 * m - m = m by omega, show (2 * m) ^ 2 = m * m * 4 by ring,
        Nat.mul_div_cancel _ (by norm_num)]
    · rw [show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 - m = m + 1 by omega,
        show (2 * m + 1) ^ 2 = 1 + 4 * (m * (m + 1)) by ring, Nat.add_mul_div_left _ _ (by norm_num)]
      simp
  rw [e] at h1
  refine ⟨_, _, ?_, h1⟩
  simp only [edgeCol, edgeRow, List.length_append, List.length_map, List.length_reverse, List.length_range]
  omega

/-- Squares of every size give a tiling of the plane, for a finite set of tiles. -/
theorem tiles_plane_of_squares {W : Set (Tile V H)} (hW : W.Finite) (h : ∀ s, Tiles W (square s)) :
    Tiles W Set.univ := by
  refine tiles_plane_of_triangles hW fun m => ?_
  obtain ⟨f, h1, h2, h3⟩ := h m
  have key : ∀ i j : ℤ, (i, j) ∈ triangle m → (i + (m - 1), j + (m - 1)) ∈ square m := by
    rintro i j ⟨a, b, c⟩
    simp only at a b c
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
  refine ⟨fun i j => f (i + (m - 1)) (j + (m - 1)), fun i j a => h1 _ _ (key i j a), fun i j a b => ?_,
    fun i j a b => ?_⟩
  · have b' := key _ _ b
    rw [add_right_comm] at b'
    simp only [add_right_comm j 1]
    exact h2 _ _ (key _ _ a) b'
  · have b' := key _ _ b
    rw [add_right_comm] at b'
    simp only [add_right_comm i 1]
    exact h3 _ _ (key _ _ a) b'

theorem exists_not_square {W : Set (Tile V H)} (hW : W.Finite) (h : ¬ Tiles W Set.univ) :
    ∃ s, ¬ Tiles W (square (s + 1)) := by
  by_contra hn
  push_neg at hn
  refine h (tiles_plane_of_squares hW fun s => (hn s).mono ?_)
  rintro ⟨i, j⟩ ⟨a1, a2, a3, a4⟩
  simp only at a1 a2 a3 a4
  refine ⟨a1, ?_, a3, ?_⟩ <;> simp only <;> push_cast <;> omega

/-- The derivations of a finite tile set have linear length exactly if the set does not tile the plane. -/
theorem linear_iff {W : Set (Tile V H)} (hW : W.Finite) :
    (∃ C : ℕ, ∀ (k : ℕ) (w v : List (V ⊕ H)), Derives (TileRule W) k w v → k ≤ C * w.length) ↔
      ¬ Tiles W Set.univ := by
  constructor
  · rintro ⟨C, hC⟩ hT
    obtain ⟨w, v, hw, hd⟩ := exists_derives_quarter (fun s => hT.mono (Set.subset_univ (square s))) (4 * (C + 1))
    have h1 := hC _ _ _ hd
    rw [hw, show (4 * (C + 1)) ^ 2 = 4 * (C + 1) * (C + 1) * 4 by ring, Nat.mul_div_cancel _ (by norm_num)] at h1
    nlinarith
  · intro h
    obtain ⟨s, hs⟩ := exists_not_square hW h
    exact ⟨s, fun k w v hd => (derives_le_linear hs hd).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩

end Lengths

section ChangeHeights

/-- A letter of height `h` on the south side of the cell `(i, j)`: the first `h` cells of the sequence
`(i, j), (i, j - 1), (i - 1, j - 1), (i - 1, j - 2), …` carry tiles. -/
def SouthHeight (F : ℤ → ℤ → Option (Tile V H)) (i j : ℤ) (h : ℕ) : Prop :=
  (∀ x : ℕ, 2 * x < h → F (i - x) (j - x) ≠ none) ∧ ∀ x : ℕ, 2 * x + 1 < h → F (i - x) (j - x - 1) ≠ none

/-- A letter of height `h` on the east side of the cell `(i, j)`: the first `h` cells of the sequence
`(i, j), (i - 1, j), (i - 1, j - 1), (i - 2, j - 1), …` carry tiles. -/
def EastHeight (F : ℤ → ℤ → Option (Tile V H)) (i j : ℤ) (h : ℕ) : Prop :=
  (∀ x : ℕ, 2 * x < h → F (i - x) (j - x) ≠ none) ∧ ∀ x : ℕ, 2 * x + 1 < h → F (i - x - 1) (j - x) ≠ none

theorem SouthHeight.succ {F : ℤ → ℤ → Option (Tile V H)} {i j : ℤ} {h : ℕ} (h0 : F i j ≠ none)
    (hE : EastHeight F i (j - 1) h) : SouthHeight F i j (h + 1) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain _ | x := x
    · simpa using h0
    · have := hE.2 x (by omega)
      rwa [show i - ((x + 1 : ℕ) : ℤ) = i - x - 1 by push_cast; ring,
        show j - ((x + 1 : ℕ) : ℤ) = j - 1 - x by push_cast; ring]
  · have := hE.1 x (by omega)
    rwa [show j - (x : ℤ) - 1 = j - 1 - x by ring]

theorem EastHeight.succ {F : ℤ → ℤ → Option (Tile V H)} {i j : ℤ} {h : ℕ} (h0 : F i j ≠ none)
    (hS : SouthHeight F (i - 1) j h) : EastHeight F i j (h + 1) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain _ | x := x
    · simpa using h0
    · have := hS.2 x (by omega)
      rwa [show i - ((x + 1 : ℕ) : ℤ) = i - 1 - x by push_cast; ring,
        show j - ((x + 1 : ℕ) : ℤ) = j - x - 1 by push_cast; ring]
  · have := hS.1 x (by omega)
    rwa [show i - (x : ℤ) - 1 = i - 1 - x by ring]

/-- The change heights of the path from the point `(a, b)` belong to the tiles behind it. -/
def Carries (F : ℤ → ℤ → Option (Tile V H)) : ℤ → ℤ → HWord (V ⊕ H) → Prop
  | _, _, [] => True
  | a, b, (.inl _, h) :: w => EastHeight F (a - 1) (b - 1) h ∧ Carries F (a - 1) b w
  | a, b, (.inr _, h) :: w => SouthHeight F (a - 1) b h ∧ Carries F a (b + 1) w

theorem carries_append {F : ℤ → ℤ → Option (Tile V H)} (u v : HWord (V ⊕ H)) : ∀ a b : ℤ,
    Carries F a b (u ++ v) ↔ Carries F a b u ∧ Carries F (stop a b u).1 (stop a b u).2 v := by
  induction u with
  | nil => intro a b; simp [Carries, stop]
  | cons z u ih =>
    intro a b
    obtain ⟨c | c, h⟩ := z
    · simp only [List.cons_append, Carries, stop, ih, and_assoc]
    · simp only [List.cons_append, Carries, stop, ih, and_assoc]

theorem Carries.mono {F G : ℤ → ℤ → Option (Tile V H)} (hFG : ∀ i j, F i j ≠ none → G i j ≠ none)
    (w : HWord (V ⊕ H)) : ∀ a b : ℤ, Carries F a b w → Carries G a b w := by
  induction w with
  | nil => intro a b _; trivial
  | cons z w ih =>
    intro a b h
    obtain ⟨c | c, k⟩ := z
    · exact ⟨⟨fun x hx => hFG _ _ (h.1.1 x hx), fun x hx => hFG _ _ (h.1.2 x hx)⟩, ih _ _ h.2⟩
    · exact ⟨⟨fun x hx => hFG _ _ (h.1.1 x hx), fun x hx => hFG _ _ (h.1.2 x hx)⟩, ih _ _ h.2⟩

theorem carries_start (F : ℤ → ℤ → Option (Tile V H)) (w : List (V ⊕ H)) : ∀ a b : ℤ, Carries F a b (start w) := by
  induction w with
  | nil => intro a b; trivial
  | cons z w ih =>
    intro a b
    obtain c | c := z
    · exact ⟨⟨by intro x h; omega, by intro x h; omega⟩, ih _ _⟩
    · exact ⟨⟨by intro x h; omega, by intro x h; omega⟩, ih _ _⟩

/-- A letter of height at least `2 m + 1` gives two cells with tiles at the distance `m` on a diagonal. -/
theorem Carries.diagonal {F : ℤ → ℤ → Option (Tile V H)} {m : ℕ} (w : HWord (V ⊕ H)) : ∀ a b : ℤ,
    Carries F a b w → ∀ z ∈ w, 2 * m < z.2 → ∃ i j, F i j ≠ none ∧ F (i - m) (j - m) ≠ none := by
  induction w with
  | nil => intro a b _ z hz; simp at hz
  | cons z w ih =>
    intro a b hf z' hz' hm
    obtain ⟨c | c, h⟩ := z
    · rcases List.mem_cons.1 hz' with rfl | hz'
      · exact ⟨_, _, by simpa using hf.1.1 0 (by simp only at hm; omega), hf.1.1 m hm⟩
      · exact ih _ _ hf.2 z' hz' hm
    · rcases List.mem_cons.1 hz' with rfl | hz'
      · exact ⟨_, _, by simpa using hf.1.1 0 (by simp only at hm; omega), hf.1.1 m hm⟩
      · exact ih _ _ hf.2 z' hz' hm

theorem stop_eq (w : HWord (V ⊕ H)) (a b : ℤ) :
    stop a b w = (a - rise (w.map Prod.fst), b + across (w.map Prod.fst)) := by
  rw [← stop_start]
  induction w generalizing a b with
  | nil => rfl
  | cons z w ih =>
    obtain ⟨c | c, h⟩ := z
    · exact ih (a - 1) b
    · exact ih a (b + 1)

/-- A derivation with change heights has a record that carries the heights. -/
theorem exists_carries {W : Set (Tile V H)} {w : List (V ⊕ H)} {v : HWord (V ⊕ H)}
    (h : ReflTransGen (CStep (TileRule W)) (start w) v) :
    ∃ F, Record W w (v.map Prod.fst) F ∧ Carries F 0 0 v := by
  induction h with
  | refl =>
    have e : (start w).map Prod.fst = w := by simp [start, List.map_map, Function.comp_def]
    rw [e]
    exact ⟨_, Record.refl W w, carries_start _ w 0 0⟩
  | tail _ st ih =>
    obtain ⟨F, hF, hC⟩ := ih
    obtain ⟨⟨t, ht⟩, len, x, u, y, letters⟩ := st
    obtain ⟨p, q, rfl⟩ : ∃ p q, u = [(Sum.inl t.west, p), (Sum.inr t.north, q)] := by
      match u, letters with
      | [(c1, p), (c2, q)], h =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
        exact ⟨p, q, by rw [h.1, h.2]⟩
    simp only [List.map_append, List.map_cons, List.map_nil] at hF
    refine ⟨put F (0 - rise (x.map Prod.fst) - 1) (0 + across (x.map Prod.fst)) t, ?_, ?_⟩
    · simpa using hF.step ht
    · set i : ℤ := 0 - rise (x.map Prod.fst) - 1 with hi
      set j : ℤ := 0 + across (x.map Prod.fst) with hj
      have hmono : ∀ c d, F c d ≠ none → put F i j t c d ≠ none := by
        intro c d hcd
        by_cases e : c = i ∧ d = j
        · rw [e.1, e.2, put_same]; simp
        · rwa [put, if_neg e]
      have h0 : put F i j t i j ≠ none := by rw [put_same]; simp
      have hC' := Carries.mono hmono _ _ _ hC
      rw [List.append_assoc, carries_append, stop_eq] at hC'
      obtain ⟨c1, c2, c3, c4⟩ := hC'
      rw [List.append_assoc, carries_append, stop_eq]
      refine ⟨c1, ?_, ?_, ?_⟩
      · exact SouthHeight.succ h0 c2
      · convert EastHeight.succ h0 c3 using 1
        exact add_sub_cancel_right _ _
      · exact c4

/-- If the tiles tile no square of size `s + 1`, all change heights are at most `2 s`. -/
theorem changeBoundedBy_of_square {W : Set (Tile V H)} {s : ℕ} (hs : ¬ Tiles W (square (s + 1))) :
    ChangeBoundedBy (TileRule W) (2 * s) := by
  intro w v h a ha
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨F, hF, hC⟩ := exists_carries h
  obtain ⟨i, j, h1, h2⟩ := Carries.diagonal v 0 0 hC a ha hlt
  exact hs (hF.square h2 (by rwa [sub_add_cancel, sub_add_cancel]))

/-- The change height of the vertical edge on the west side of the cell `(i, j)`, if all steps to the left
and above are done. -/
def heightV (i j : ℕ) : ℕ := if j ≤ i then 2 * j else 2 * i + 1

/-- The change height of the horizontal edge on the north side of the cell `(i, j)`. -/
def heightH (i j : ℕ) : ℕ := if i ≤ j then 2 * i else 2 * j + 1

theorem heightV_succ (i j : ℕ) : heightV i (j + 1) = heightH i j + 1 := by
  unfold heightV heightH; split_ifs <;> omega

theorem heightH_succ (i j : ℕ) : heightH (i + 1) j = heightV i j + 1 := by
  unfold heightV heightH; split_ifs <;> omega

/-- The derivation that fills a square of size `s` ends with a letter of change height `2 s - 1`. -/
theorem exists_change_height {W : Set (Tile V H)} {s : ℕ} (hs : 1 ≤ s) (h : Tiles W (square s)) :
    ∃ (w : List (V ⊕ H)) (v : HWord (V ⊕ H)), ReflTransGen (CStep (TileRule W)) (start w) v ∧
      ∃ a ∈ v, a.2 = 2 * s - 1 := by
  obtain ⟨P, Q, hr⟩ := exists_edges h
  let A : ℕ → ℕ → (V ⊕ H) × ℕ := fun i j => (.inl (P i j), heightV i j)
  let B : ℕ → ℕ → (V ⊕ H) × ℕ := fun i j => (.inr (Q i j), heightH i j)
  let R : HWord (V ⊕ H) → HWord (V ⊕ H) → Prop := fun l r =>
    ∃ i < s, ∃ j < s, l = [A i j, B i j] ∧ r = [B (i + 1) j, A i (j + 1)]
  have h1 : Derives R (s * s) _ _ := derives_rectangle A B s s fun i hi j hj => ⟨i, hi, j, hj, rfl, rfl⟩
  have h2 : ReflTransGen (CStep (TileRule W)) (edgeCol A s 0 ++ edgeRow B 0 s) (edgeRow B s s ++ edgeCol A s s) := by
    refine ReflTransGen.mono ?_ h1.reach
    rintro _ _ ⟨⟨i, hi, j, hj, rfl, rfl⟩, x, y⟩
    have := CStep.mk (hr i hi j hj) rfl x [A i j, B i j] y rfl
    simpa [A, B, heightV_succ, heightH_succ] using this
  have e : edgeCol A s 0 ++ edgeRow B 0 s =
      start (edgeCol (fun i j => (Sum.inl (P i j) : V ⊕ H)) s 0 ++ edgeRow (fun i j => Sum.inr (Q i j)) 0 s) := by
    simp [start, edgeCol, edgeRow, A, B, heightV, heightH, Function.comp_def]
  rw [e] at h2
  refine ⟨_, _, h2, A (s - 1) s, ?_, ?_⟩
  · refine List.mem_append_right _ (List.mem_map.2 ⟨s - 1, ?_, rfl⟩)
    simp only [List.mem_reverse, List.mem_range]
    omega
  · simp only [A, heightV]
    rw [if_neg (by omega)]
    omega

/-- The change heights of a finite tile set are bounded exactly if the set does not tile the plane. -/
theorem changeBounded_iff {W : Set (Tile V H)} (hW : W.Finite) :
    ChangeBounded (TileRule W) ↔ ¬ Tiles W Set.univ := by
  constructor
  · rintro ⟨c, hc⟩ hT
    obtain ⟨w, v, hv, a, ha, e⟩ := exists_change_height (s := c + 1) (by omega) (hT.mono (Set.subset_univ _))
    have := hc w v hv a ha
    omega
  · intro h
    obtain ⟨s, hs⟩ := exists_not_square hW h
    exact ⟨_, changeBoundedBy_of_square hs⟩

end ChangeHeights

section Undecidability

/-- Even letters are colors of vertical sides, odd letters are colors of horizontal sides. -/
theorem tileRule_code (L : List (ℕ × ℕ × ℕ × ℕ)) (l r : List (ℕ ⊕ ℕ)) (h : TileRule (tileSet L) l r) :
    pairSystem (tileRules L) (l.map (Sum.elim (2 * ·) (2 * · + 1))) (r.map (Sum.elim (2 * ·) (2 * · + 1))) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨_, List.mem_map_of_mem ht, by simp, by simp⟩

theorem tileRule_decode (L : List (ℕ × ℕ × ℕ × ℕ)) (l r : List ℕ) (h : pairSystem (tileRules L) l r) :
    TileRule (tileSet L) (l.map fun n => if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2))
      (r.map fun n => if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)) := by
  obtain ⟨p, hp, rfl, rfl⟩ := h
  obtain ⟨⟨w, n, s, e⟩, ht, rfl⟩ := List.mem_map.1 hp
  have a1 : ∀ k : ℕ, (2 * k) % 2 = 0 := fun k => by omega
  have a2 : ∀ k : ℕ, (2 * k) / 2 = k := fun k => by omega
  have a3 : ∀ k : ℕ, ¬ (2 * k + 1) % 2 = 0 := fun k => by omega
  have a4 : ∀ k : ℕ, (2 * k + 1) / 2 = k := fun k => by omega
  simp only [List.map_cons, List.map_nil, a1, a2, a3, a4, if_true, if_false]
  exact TileRule.mk (W := tileSet L) ⟨w, n, s, e⟩ ht

/-- The rules of a list of tiles are change-bounded exactly if the tiles do not tile the plane. -/
theorem changeBounded_tileRules (L : List (ℕ × ℕ × ℕ × ℕ)) :
    ChangeBounded (pairSystem (tileRules L)) ↔ ¬ TilesPlane L := by
  rw [TilesPlane, ← changeBounded_iff (tileSet_finite L)]
  exact exists_congr fun c => ⟨.of_map _ (tileRule_code L), .of_map _ (tileRule_decode L)⟩

/-- A predicate on systems that holds for the rules of a list of tiles exactly if the tiles do not tile the
plane is undecidable. -/
theorem not_computable_of_tileRules (berger : ¬ ComputablePred TilesPlane)
    (C : List ((ℕ × ℕ) × (ℕ × ℕ)) → Prop) (hC : ∀ L, C (tileRules L) ↔ ¬ TilesPlane L) : ¬ ComputablePred C := by
  intro h
  have h1 : ComputablePred fun L => C (tileRules L) :=
    ComputablePred.computable_of_manyOneReducible ⟨tileRules, primrec_tileRules.to_comp, fun _ => Iff.rfl⟩ h
  rw [show (fun L => C (tileRules L)) = fun L => ¬ TilesPlane L from funext fun L => propext (hC L)] at h1
  have h2 := h1.not
  simp only [not_not] at h2
  exact berger h2

/-- Change-boundedness is undecidable for systems with two letters on each side of each rule. -/
theorem not_computable_changeBounded (berger : ¬ ComputablePred TilesPlane) :
    ¬ ComputablePred fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) => ChangeBounded (pairSystem R) :=
  not_computable_of_tileRules berger _ changeBounded_tileRules

/-- A class of systems is undecidable if it contains all match-bounded systems and all its members have
derivations of linear length. -/
theorem barrier_linear (berger : ¬ ComputablePred TilesPlane) (C : List ((ℕ × ℕ) × (ℕ × ℕ)) → Prop)
    (h1 : ∀ R, MatchBounded (pairSystem R) → C R)
    (h2 : ∀ R, C R → ∃ c : ℕ, ∀ (k : ℕ) (w v : List ℕ), Derives (pairSystem R) k w v → k ≤ c * w.length) :
    ¬ ComputablePred C := by
  refine not_computable_of_tileRules berger C fun L => ⟨fun h => ?_, fun h => h1 _ ((matchBounded_tileRules L).2 h)⟩
  obtain ⟨c, hc⟩ := h2 _ h
  refine (linear_iff (tileSet_finite L)).1 ⟨c, fun k w v hd => ?_⟩
  simpa using hc k _ _ (hd.map _ (tileRule_code L))

end Undecidability

end ObservationBoundary.Meta.MatchBounds
