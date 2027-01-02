/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import Mathlib.Computability.Reduce
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Match bounds of string rewriting systems and Wang tiles

A step with match heights replaces a factor of a word and gives every new letter the least height of
the replaced factor plus one. A system is match-bounded if the heights of all words that are reachable
from words with heights zero have a common bound (Geser, Hofbauer and Waldmann).

A Wang tile with the colors `w`, `n`, `s`, `e` of its four sides gives the rule `w n → s e`. A word is a
path in the grid, a step puts one tile into the cell to the lower right of the path, and the height of a
new letter is the size of the largest triangle of tiles that ends at this cell. So the least match bound
of the system is the size of the largest triangle that the tile set tiles, and the system of a finite
tile set is match-bounded exactly if the tile set does not tile the plane.
-/

namespace ObservationBoundary.Meta.MatchBounds

open Relation Filter

section Heights

variable {α β : Type*}

/-- Words in which every letter carries a height. -/
abbrev HWord (α : Type*) := List (α × ℕ)

/-- A step with match heights: the factor `u` with the letters `l` is replaced by the letters of `r`, and
every new letter gets the least height of `u` plus one. -/
inductive MStep (R : List α → List α → Prop) : HWord α → HWord α → Prop
  | mk {l r : List α} (rule : R l r) (x u y : HWord α) (letters : u.map Prod.fst = l) (m : ℕ)
      (mem : m ∈ u.map Prod.snd) (least : ∀ n ∈ u.map Prod.snd, m ≤ n) :
      MStep R (x ++ u ++ y) (x ++ r.map (fun a => (a, m + 1)) ++ y)

/-- The word `w` with all heights zero. -/
def start (w : List α) : HWord α := w.map fun a => (a, 0)

/-- All heights that are reachable from heights zero are at most `c`. -/
def MatchBoundedBy (R : List α → List α → Prop) (c : ℕ) : Prop :=
  ∀ (w : List α) (v : HWord α), ReflTransGen (MStep R) (start w) v → ∀ a ∈ v, a.2 ≤ c

/-- The reachable heights have a common bound. -/
def MatchBounded (R : List α → List α → Prop) : Prop := ∃ c, MatchBoundedBy R c

theorem MStep.map {R : List α → List α → Prop} {S : List β → List β → Prop} (σ : α → β)
    (h : ∀ l r, R l r → S (l.map σ) (r.map σ)) {u v : HWord α} (st : MStep R u v) :
    MStep S (u.map (Prod.map σ id)) (v.map (Prod.map σ id)) := by
  obtain ⟨rule, x, u, y, letters, m, mem, least⟩ := st
  rename_i l r
  have e : (r.map fun a => (a, m + 1)).map (Prod.map σ id) = (r.map σ).map fun a => (a, m + 1) := by
    simp [List.map_map, Function.comp_def]
  have hs : (u.map (Prod.map σ id)).map Prod.snd = u.map Prod.snd := by
    simp [List.map_map, Function.comp_def]
  rw [List.map_append, List.map_append, List.map_append, List.map_append, e]
  refine MStep.mk (h l r rule) _ _ _ ?_ m (hs ▸ mem) (hs ▸ least)
  rw [← letters]
  simp [List.map_map, Function.comp_def]

/-- Heights pass through every renaming of the letters. -/
theorem MatchBoundedBy.of_map {R : List α → List α → Prop} {S : List β → List β → Prop} (σ : α → β)
    (h : ∀ l r, R l r → S (l.map σ) (r.map σ)) {c : ℕ} (hS : MatchBoundedBy S c) :
    MatchBoundedBy R c := by
  intro w v hv a ha
  have hs : (start w).map (Prod.map σ id) = start (w.map σ) := by
    simp [start, List.map_map, Function.comp_def]
  have key := ReflTransGen.lift (List.map (Prod.map σ id)) (fun _ _ st => MStep.map σ h st) hv
  rw [hs] at key
  exact hS (w.map σ) _ key (Prod.map σ id a) (List.mem_map_of_mem ha)

end Heights

section Tiles

variable {V H : Type*}

/-- A Wang tile with the colors of its west, north, south and east side. -/
structure Tile (V H : Type*) where
  west : V
  north : H
  south : H
  east : V

/-- The set `W` of tiles tiles the set `S` of cells. A cell is given by its row, counted downward, and its
column, counted to the right. -/
def Tiles (W : Set (Tile V H)) (S : Set (ℤ × ℤ)) : Prop :=
  ∃ f : ℤ → ℤ → Tile V H, (∀ i j, (i, j) ∈ S → f i j ∈ W) ∧
    (∀ i j, (i, j) ∈ S → (i, j + 1) ∈ S → (f i j).east = (f i (j + 1)).west) ∧
    ∀ i j, (i, j) ∈ S → (i + 1, j) ∈ S → (f i j).south = (f (i + 1) j).north

theorem Tiles.mono {W : Set (Tile V H)} {S T : Set (ℤ × ℤ)} (h : Tiles W T) (hST : S ⊆ T) : Tiles W S := by
  obtain ⟨f, h1, h2, h3⟩ := h
  exact ⟨f, fun i j a => h1 i j (hST a), fun i j a b => h2 i j (hST a) (hST b),
    fun i j a b => h3 i j (hST a) (hST b)⟩

/-- The triangle of size `m` with its right angle at the lower right cell `(0, 0)`. -/
def triangle (m : ℕ) : Set (ℤ × ℤ) := {p | p.1 ≤ 0 ∧ p.2 ≤ 0 ∧ -p.1 - p.2 < m}

/-- The rule `w n → s e` of each tile. Colors of vertical and of horizontal sides are different letters. -/
inductive TileRule (W : Set (Tile V H)) : List (V ⊕ H) → List (V ⊕ H) → Prop
  | mk (t : Tile V H) (ht : t ∈ W) :
      TileRule W [.inl t.west, .inr t.north] [.inr t.south, .inl t.east]

/-- The placed tiles belong to `W`, and neighbors match. -/
structure Placed (W : Set (Tile V H)) (F : ℤ → ℤ → Option (Tile V H)) : Prop where
  mem : ∀ i j t, F i j = some t → t ∈ W
  row : ∀ i j t t', F i j = some t → F i (j + 1) = some t' → t.east = t'.west
  col : ∀ i j t t', F i j = some t → F (i + 1) j = some t' → t.south = t'.north

/-- The triangle of size `h` with the corner `(i, j)` carries tiles. -/
def Filled (F : ℤ → ℤ → Option (Tile V H)) (i j : ℤ) (h : ℕ) : Prop :=
  ∀ x y : ℕ, x + y < h → ∃ t, F (i - x) (j - y) = some t

/-- The word is a path from the point `(a, b)` along the lower right side of the placed tiles. A vertical
letter goes up, a horizontal letter goes to the right. Each letter is the color of the tile behind it, its
height is the size of a filled triangle, and the cells in front of it are free. -/
def Fits (F : ℤ → ℤ → Option (Tile V H)) : ℤ → ℤ → HWord (V ⊕ H) → Prop
  | _, _, [] => True
  | a, b, (.inl c, h) :: w => ((∀ t, F (a - 1) (b - 1) = some t → t.east = c) ∧
      Filled F (a - 1) (b - 1) h ∧ ∀ y, b ≤ y → F (a - 1) y = none) ∧ Fits F (a - 1) b w
  | a, b, (.inr c, h) :: w => ((∀ t, F (a - 1) b = some t → t.south = c) ∧
      Filled F (a - 1) b h ∧ ∀ x, a ≤ x → F x b = none) ∧ Fits F a (b + 1) w

/-- The end point of the path. -/
def stop : ℤ → ℤ → HWord (V ⊕ H) → ℤ × ℤ
  | a, b, [] => (a, b)
  | a, b, (.inl _, _) :: w => stop (a - 1) b w
  | a, b, (.inr _, _) :: w => stop a (b + 1) w

theorem stop_mono (w : HWord (V ⊕ H)) : ∀ a b : ℤ, (stop a b w).1 ≤ a ∧ b ≤ (stop a b w).2 := by
  induction w with
  | nil => intro a b; exact ⟨le_refl _, le_refl _⟩
  | cons z w ih =>
    intro a b
    obtain ⟨c | c, h⟩ := z
    · obtain ⟨h1, h2⟩ := ih (a - 1) b
      exact ⟨by simp only [stop]; omega, by simpa only [stop] using h2⟩
    · obtain ⟨h1, h2⟩ := ih a (b + 1)
      exact ⟨by simpa only [stop] using h1, by simp only [stop]; omega⟩

theorem fits_append {F : ℤ → ℤ → Option (Tile V H)} (u v : HWord (V ⊕ H)) : ∀ a b : ℤ,
    Fits F a b (u ++ v) ↔ Fits F a b u ∧ Fits F (stop a b u).1 (stop a b u).2 v := by
  induction u with
  | nil => intro a b; simp [Fits, stop]
  | cons z u ih =>
    intro a b
    obtain ⟨c | c, h⟩ := z
    · simp only [List.cons_append, Fits, stop, ih, and_assoc]
    · simp only [List.cons_append, Fits, stop, ih, and_assoc]

/-- One more tile. -/
def put (F : ℤ → ℤ → Option (Tile V H)) (i j : ℤ) (t : Tile V H) : ℤ → ℤ → Option (Tile V H) :=
  fun x y => if x = i ∧ y = j then some t else F x y

theorem put_same (F : ℤ → ℤ → Option (Tile V H)) (i j : ℤ) (t : Tile V H) : put F i j t i j = some t := by
  simp [put]

theorem put_row (F : ℤ → ℤ → Option (Tile V H)) {i x : ℤ} (j y : ℤ) (t : Tile V H) (h : x ≠ i) :
    put F i j t x y = F x y := by simp [put, h]

theorem put_col (F : ℤ → ℤ → Option (Tile V H)) (i x : ℤ) {j y : ℤ} (t : Tile V H) (h : y ≠ j) :
    put F i j t x y = F x y := by simp [put, h]

theorem Filled.put {F : ℤ → ℤ → Option (Tile V H)} {a b : ℤ} {h : ℕ} (hF : Filled F a b h) (i j : ℤ)
    (t : Tile V H) : Filled (put F i j t) a b h := by
  intro x y hxy
  by_cases e : a - x = i ∧ b - y = j
  · exact ⟨t, by simp [MatchBounds.put, e]⟩
  · obtain ⟨s, hs⟩ := hF x y hxy
    exact ⟨s, by rw [MatchBounds.put, if_neg e, hs]⟩

theorem fits_put_before {F : ℤ → ℤ → Option (Tile V H)} {i j : ℤ} (t : Tile V H) (w : HWord (V ⊕ H)) :
    ∀ a b : ℤ, i < (stop a b w).1 → (stop a b w).2 ≤ j → Fits F a b w → Fits (put F i j t) a b w := by
  induction w with
  | nil => intro a b _ _ _; trivial
  | cons z w ih =>
    intro a b h1 h2 hf
    obtain ⟨c | c, h⟩ := z
    · obtain ⟨⟨f1, f2, f3⟩, f4⟩ := hf
      have k := stop_mono w (a - 1) b
      simp only [stop] at h1 h2
      have hr : a - 1 ≠ i := by omega
      refine ⟨⟨?_, f2.put i j t, ?_⟩, ih _ _ h1 h2 f4⟩
      · intro s hs
        rw [put_row F _ _ t hr] at hs
        exact f1 s hs
      · intro y hy
        rw [put_row F _ _ t hr]
        exact f3 y hy
    · obtain ⟨⟨f1, f2, f3⟩, f4⟩ := hf
      have k := stop_mono w a (b + 1)
      simp only [stop] at h1 h2
      have hr : b ≠ j := by omega
      refine ⟨⟨?_, f2.put i j t, ?_⟩, ih _ _ h1 h2 f4⟩
      · intro s hs
        rw [put_col F _ _ t hr] at hs
        exact f1 s hs
      · intro x hx
        rw [put_col F _ _ t hr]
        exact f3 x hx

theorem fits_put_after {F : ℤ → ℤ → Option (Tile V H)} {i j : ℤ} (t : Tile V H) (w : HWord (V ⊕ H)) :
    ∀ a b : ℤ, a ≤ i → j < b → Fits F a b w → Fits (put F i j t) a b w := by
  induction w with
  | nil => intro a b _ _ _; trivial
  | cons z w ih =>
    intro a b h1 h2 hf
    obtain ⟨c | c, h⟩ := z
    · obtain ⟨⟨f1, f2, f3⟩, f4⟩ := hf
      have hr : a - 1 ≠ i := by omega
      refine ⟨⟨?_, f2.put i j t, ?_⟩, ih _ _ (by omega) h2 f4⟩
      · intro s hs
        rw [put_row F _ _ t hr] at hs
        exact f1 s hs
      · intro y hy
        rw [put_row F _ _ t hr]
        exact f3 y hy
    · obtain ⟨⟨f1, f2, f3⟩, f4⟩ := hf
      have hr : b ≠ j := by omega
      refine ⟨⟨?_, f2.put i j t, ?_⟩, ih _ _ h1 (by omega) f4⟩
      · intro s hs
        rw [put_col F _ _ t hr] at hs
        exact f1 s hs
      · intro x hx
        rw [put_col F _ _ t hr]
        exact f3 x hx

/-- A tile in the free cell to the lower right of a corner of the path. -/
theorem fits_put {W : Set (Tile V H)} {F : ℤ → ℤ → Option (Tile V H)} (hF : Placed W F) {a b : ℤ}
    {t : Tile V H} (ht : t ∈ W) {x y : HWord (V ⊕ H)} {p q m : ℕ} (hp : m ≤ p) (hq : m ≤ q)
    (hv : Fits F a b (x ++ [(Sum.inl t.west, p), (Sum.inr t.north, q)] ++ y)) :
    Placed W (put F ((stop a b x).1 - 1) (stop a b x).2 t) ∧
      Fits (put F ((stop a b x).1 - 1) (stop a b x).2 t) a b
        (x ++ ([Sum.inr t.south, Sum.inl t.east].map fun a => (a, m + 1)) ++ y) := by
  rw [fits_append, fits_append] at hv
  obtain ⟨⟨hx, hu⟩, hy⟩ := hv
  have hs : stop a b (x ++ [(Sum.inl t.west, p), (Sum.inr t.north, q)]) =
      ((stop a b x).1 - 1, (stop a b x).2 + 1) := by
    clear hx hu hy
    induction x generalizing a b with
    | nil => simp [stop]
    | cons z x ih => obtain ⟨c | c, h⟩ := z <;> simpa only [List.cons_append, stop] using ih
  rw [hs] at hy
  set i := (stop a b x).1 with hi
  set j := (stop a b x).2 with hj
  obtain ⟨⟨w1, w2, w3⟩, ⟨n1, n2, n3⟩, -⟩ := hu
  have fill : Filled (put F (i - 1) j t) (i - 1) j (m + 1) := by
    intro c d hcd
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rcases Nat.eq_zero_or_pos c with rfl | hc
      · exact ⟨t, by simp [put]⟩
      · obtain ⟨s, hs⟩ := (n2.put (i - 1) j t) (c - 1) 0 (by omega)
        refine ⟨s, ?_⟩
        rw [← hs]
        congr 1
        push_cast [Nat.cast_sub hc]
        ring
    · obtain ⟨s, hs⟩ := (w2.put (i - 1) j t) c (d - 1) (by omega)
      refine ⟨s, ?_⟩
      rw [← hs]
      congr 1
      push_cast [Nat.cast_sub hd]
      ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro c d s h
    by_cases e : c = i - 1 ∧ d = j
    · obtain ⟨rfl, rfl⟩ := e
      rw [put_same] at h
      exact Option.some.inj h ▸ ht
    · rw [put, if_neg e] at h
      exact hF.mem c d s h
  · intro c d s s' h h'
    by_cases e : c = i - 1 ∧ d = j
    · obtain ⟨rfl, rfl⟩ := e
      rw [put_col F _ _ t (by omega), w3 _ (by omega)] at h'
      exact absurd h' (by simp)
    · rw [put, if_neg e] at h
      by_cases e' : c = i - 1 ∧ d + 1 = j
      · obtain ⟨rfl, e2⟩ := e'
        rw [e2, put_same] at h'
        rw [← Option.some.inj h']
        exact w1 s (by rw [← h]; congr 1; omega)
      · rw [put, if_neg e'] at h'
        exact hF.row c d s s' h h'
  · intro c d s s' h h'
    by_cases e : c = i - 1 ∧ d = j
    · obtain ⟨rfl, rfl⟩ := e
      rw [put_row F _ _ t (by omega), n3 _ (by omega)] at h'
      exact absurd h' (by simp)
    · rw [put, if_neg e] at h
      by_cases e' : c + 1 = i - 1 ∧ d = j
      · obtain ⟨e1, rfl⟩ := e'
        rw [e1, put_same] at h'
        rw [← Option.some.inj h']
        exact n1 s (by rw [← h]; congr 1; omega)
      · rw [put, if_neg e'] at h'
        exact hF.col c d s s' h h'
  · rw [fits_append, fits_append]
    have hs' : stop a b (x ++ [(Sum.inr t.south, m + 1), (Sum.inl t.east, m + 1)]) = (i - 1, j + 1) := by
      rw [hi, hj]
      clear hx hy hs w1 w2 w3 n1 n2 n3 fill hi hj
      induction x generalizing a b with
      | nil => simp [stop]
      | cons z x ih => obtain ⟨c | c, h⟩ := z <;> simpa only [List.cons_append, stop] using ih
    simp only [List.map_cons, List.map_nil]
    rw [hs']
    refine ⟨⟨fits_put_before t x a b (by omega) (le_refl _) hx, ?_⟩, fits_put_after t y _ _ (le_refl _) (by omega) hy⟩
    rw [← hi, ← hj]
    refine ⟨⟨?_, fill, ?_⟩, ⟨?_, ?_, ?_⟩, trivial⟩
    · intro s h
      rw [put_same] at h
      rw [← Option.some.inj h]
    · intro c hc
      rw [put_row F _ _ t (by omega)]
      exact n3 c (by omega)
    · intro s h
      rw [add_sub_cancel_right, put_same] at h
      rw [← Option.some.inj h]
    · rw [add_sub_cancel_right]
      exact fill
    · intro d hd
      rw [put_col F _ _ t (by omega)]
      exact w3 d (by omega)

/-- A step puts one tile into the free cell to the lower right of the path. -/
theorem fits_step {W : Set (Tile V H)} {F : ℤ → ℤ → Option (Tile V H)} (hF : Placed W F) {a b : ℤ}
    {v v' : HWord (V ⊕ H)} (hv : Fits F a b v) (st : MStep (TileRule W) v v') :
    ∃ F', Placed W F' ∧ Fits F' a b v' := by
  obtain ⟨⟨t, ht⟩, x, u, y, letters, m, mem, least⟩ := st
  obtain ⟨p, q, rfl⟩ : ∃ p q, u = [(Sum.inl t.west, p), (Sum.inr t.north, q)] := by
    match u, letters with
    | [(c1, p), (c2, q)], h =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      exact ⟨p, q, by rw [h.1, h.2]⟩
  exact ⟨_, fits_put hF ht (least p (by simp)) (least q (by simp)) hv⟩

theorem fits_start (w : List (V ⊕ H)) : ∀ a b : ℤ, Fits (fun _ _ => none) a b (start w) := by
  induction w with
  | nil => intro a b; trivial
  | cons z w ih =>
    intro a b
    obtain c | c := z
    · exact ⟨⟨by simp, by intro x y h; omega, by simp⟩, ih _ _⟩
    · exact ⟨⟨by simp, by intro x y h; omega, by simp⟩, ih _ _⟩

theorem Fits.filled {F : ℤ → ℤ → Option (Tile V H)} (w : HWord (V ⊕ H)) : ∀ a b : ℤ, Fits F a b w →
    ∀ z ∈ w, ∃ i j, Filled F i j z.2 := by
  induction w with
  | nil => intro a b _ z hz; simp at hz
  | cons z w ih =>
    intro a b hf z' hz'
    obtain ⟨c | c, h⟩ := z
    · rcases List.mem_cons.1 hz' with rfl | hz'
      · exact ⟨_, _, hf.1.2.1⟩
      · exact ih _ _ hf.2 z' hz'
    · rcases List.mem_cons.1 hz' with rfl | hz'
      · exact ⟨_, _, hf.1.2.1⟩
      · exact ih _ _ hf.2 z' hz'

/-- A letter of height `h` gives a tiled triangle of size `h`. -/
theorem tiles_of_height {W : Set (Tile V H)} {w : List (V ⊕ H)} {v : HWord (V ⊕ H)}
    (hv : ReflTransGen (MStep (TileRule W)) (start w) v) {z : (V ⊕ H) × ℕ} (hz : z ∈ v) (h0 : 0 < z.2) :
    Tiles W (triangle z.2) := by
  obtain ⟨F, hF, hfit⟩ : ∃ F, Placed W F ∧ Fits F 0 0 v := by
    clear hz
    induction hv with
    | refl => exact ⟨fun _ _ => none, ⟨by simp, by simp, by simp⟩, fits_start w 0 0⟩
    | tail _ st ih =>
      obtain ⟨F, hF, hfit⟩ := ih
      exact fits_step hF hfit st
  obtain ⟨i, j, hfill⟩ := Fits.filled v 0 0 hfit z hz
  obtain ⟨t0, -⟩ := hfill 0 0 (by omega)
  have key : ∀ c d : ℤ, (c, d) ∈ triangle z.2 → F (i + c) (j + d) = some ((F (i + c) (j + d)).getD t0) := by
    intro c d hcd
    obtain ⟨h1, h2, h3⟩ := hcd
    simp only at h1 h2 h3
    obtain ⟨t, ht⟩ := hfill (-c).toNat (-d).toNat (by omega)
    have e1 : i - ((-c).toNat : ℤ) = i + c := by omega
    have e2 : j - ((-d).toNat : ℤ) = j + d := by omega
    rw [e1, e2] at ht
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

/-- One step at each tile of a staircase. -/
theorem layer {W : Set (Tile V H)} (h : ℕ) (ts : List (Tile V H)) (hts : ∀ t ∈ ts, t ∈ W) :
    ∀ x y : HWord (V ⊕ H), ReflTransGen (MStep (TileRule W))
      (x ++ ts.flatMap (fun t => [(Sum.inl t.west, h), (Sum.inr t.north, h)]) ++ y)
      (x ++ ts.flatMap (fun t => [(Sum.inr t.south, h + 1), (Sum.inl t.east, h + 1)]) ++ y) := by
  induction ts with
  | nil => intro x y; exact ReflTransGen.refl
  | cons t ts ih =>
    intro x y
    have st := MStep.mk (TileRule.mk t (hts t List.mem_cons_self)) x
      [(Sum.inl t.west, h), (Sum.inr t.north, h)]
      (ts.flatMap (fun t => [(Sum.inl t.west, h), (Sum.inr t.north, h)]) ++ y) rfl h (by simp) (by simp)
    have rest := ih (fun s hs => hts s (List.mem_cons_of_mem _ hs))
      (x ++ [(Sum.inr t.south, h + 1), (Sum.inl t.east, h + 1)]) y
    refine ReflTransGen.head ?_ (by simpa [List.append_assoc] using rest)
    simpa [List.append_assoc] using st

theorem peel {γ : Type*} (S E : ℕ → γ) (m : ℕ) :
    (List.range (m + 1)).flatMap (fun k => [S k, E k]) =
      [S 0] ++ (List.range m).flatMap (fun k => [E k, S (k + 1)]) ++ [E m] := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.range_succ (n := m), List.flatMap_append]
    simp [List.append_assoc]

/-- A tiled triangle of size `m + 1` gives a derivation from its staircase to a letter of height `m + 1`. -/
theorem height_of_tiles {W : Set (Tile V H)} (f : ℤ → ℤ → Tile V H) (m : ℕ) :
    (∀ i j, (i, j) ∈ triangle (m + 1) → f i j ∈ W) →
    (∀ i j, (i, j) ∈ triangle (m + 1) → (i, j + 1) ∈ triangle (m + 1) → (f i j).east = (f i (j + 1)).west) →
    (∀ i j, (i, j) ∈ triangle (m + 1) → (i + 1, j) ∈ triangle (m + 1) → (f i j).south = (f (i + 1) j).north) →
    ∀ (h : ℕ) (x y : HWord (V ⊕ H)), ∃ v, ReflTransGen (MStep (TileRule W))
      (x ++ ((List.range (m + 1)).map fun k : ℕ => f (-k) (k - m)).flatMap
        (fun t => [(Sum.inl t.west, h), (Sum.inr t.north, h)]) ++ y) v ∧ ∃ z ∈ v, z.2 = h + (m + 1) := by
  induction m with
  | zero =>
    intro h1 _ _ h x y
    refine ⟨_, layer h _ ?_ x y, (Sum.inr (f 0 0).south, h + 1), ?_, rfl⟩
    · intro t ht
      simp only [zero_add, List.range_one, List.map_cons, List.map_nil, List.mem_singleton] at ht
      subst ht
      exact h1 _ _ (by simp [triangle])
    · simp
  | succ m ih =>
    intro h1 h2 h3 h x y
    have sub : ∀ i j, (i, j) ∈ triangle (m + 1) → (i, j) ∈ triangle (m + 1 + 1) := by
      rintro i j ⟨a, b, c⟩
      exact ⟨a, b, by push_cast at c ⊢; omega⟩
    obtain ⟨v, hv, hz⟩ := ih (fun i j a => h1 i j (sub i j a)) (fun i j a b => h2 i j (sub i j a) (sub _ _ b))
      (fun i j a b => h3 i j (sub i j a) (sub _ _ b)) (h + 1)
      (x ++ [(Sum.inr (f 0 (-(m + 1))).south, h + 1)])
      ([(Sum.inl (f (-(m + 1)) 0).east, h + 1)] ++ y)
    refine ⟨v, ReflTransGen.trans (layer h _ ?_ x y) ?_, ?_⟩
    · intro t ht
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
      have := List.mem_range.1 hk
      exact h1 _ _ ⟨by simp, by push_cast; omega, by push_cast; omega⟩
    · convert hv using 1
      rw [List.flatMap_map, peel (fun k : ℕ => ((Sum.inr (f (-k) (k - ((m + 1 : ℕ) : ℤ))).south : V ⊕ H), h + 1))
        (fun k : ℕ => ((Sum.inl (f (-k) (k - ((m + 1 : ℕ) : ℤ))).east : V ⊕ H), h + 1)) (m + 1), List.flatMap_map]
      have e : (List.range (m + 1)).flatMap (fun k : ℕ =>
            [((Sum.inl (f (-k) (k - ((m + 1 : ℕ) : ℤ))).east : V ⊕ H), h + 1),
             ((Sum.inr (f (-((k + 1 : ℕ) : ℤ)) (((k + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ))).south : V ⊕ H), h + 1)]) =
          (List.range (m + 1)).flatMap (fun k : ℕ =>
            [((Sum.inl (f (-k) (k - m)).west : V ⊕ H), h + 1), ((Sum.inr (f (-k) (k - m)).north : V ⊕ H), h + 1)]) := by
        refine List.flatMap_congr ?_
        intro k hk
        have hk := List.mem_range.1 hk
        have a1 := h2 (-k) (k - ((m + 1 : ℕ) : ℤ)) ⟨by simp, by push_cast; omega, by push_cast; omega⟩
          ⟨by simp, by push_cast; omega, by push_cast; omega⟩
        have a2 := h3 (-((k + 1 : ℕ) : ℤ)) (((k + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ))
          ⟨by push_cast; omega, by push_cast; omega, by push_cast; omega⟩
          ⟨by push_cast; omega, by push_cast; omega, by push_cast; omega⟩
        have b1 : (k : ℤ) - ((m + 1 : ℕ) : ℤ) + 1 = k - m := by push_cast; ring
        have b2 : -((k + 1 : ℕ) : ℤ) + 1 = -k := by push_cast; ring
        have b3 : ((k + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = k - m := by push_cast; ring
        rw [b1] at a1
        rw [b2] at a2
        rw [a1, a2, b3]
      rw [e]
      simp [List.append_assoc]
    · obtain ⟨z, hz, e⟩ := hz
      exact ⟨z, hz, by omega⟩

/-- The heights are bounded by `c` exactly if the tile set tiles no triangle of size `c + 1`. So the least
match bound is the size of the largest tiled triangle. -/
theorem matchBoundedBy_iff (W : Set (Tile V H)) (c : ℕ) :
    MatchBoundedBy (TileRule W) c ↔ ¬ Tiles W (triangle (c + 1)) := by
  constructor
  · rintro hb ⟨f, h1, h2, h3⟩
    obtain ⟨v, hv, z, hz, e⟩ := height_of_tiles f c h1 h2 h3 0 [] []
    have hs : ([] ++ ((List.range (c + 1)).map fun k : ℕ => f (-k) (k - c)).flatMap
        (fun t => [((Sum.inl t.west : V ⊕ H), 0), ((Sum.inr t.north : V ⊕ H), 0)]) ++ [] : HWord (V ⊕ H)) =
        start (((List.range (c + 1)).map fun k : ℕ => f (-k) (k - c)).flatMap
          fun t => [Sum.inl t.west, Sum.inr t.north]) := by
      simp [start, List.map_flatMap]
    rw [hs] at hv
    have := hb _ v hv z hz
    omega
  · intro hn w v hv z hz
    by_contra hlt
    refine hn ((tiles_of_height hv hz (by omega)).mono ?_)
    rintro ⟨i, j⟩ ⟨a, b, d⟩
    exact ⟨a, b, by simp only at d ⊢; push_cast at d ⊢; omega⟩

/-- Triangles of every size give a tiling of the plane, for a finite set of tiles. -/
theorem tiles_plane_of_triangles {W : Set (Tile V H)} (hW : W.Finite) (h : ∀ m, Tiles W (triangle m)) :
    Tiles W Set.univ := by
  choose f h1 h2 h3 using h
  let U := hyperfilter ℕ
  have big : ∀ i j : ℤ, ∀ᶠ m : ℕ in (U : Filter ℕ), (i - m, j - m) ∈ triangle (4 * m + 1) := by
    intro i j
    refine Nat.hyperfilter_le_atTop (eventually_atTop.2 ⟨i.natAbs + j.natAbs, fun m hm => ?_⟩)
    refine ⟨?_, ?_, ?_⟩ <;> simp only <;> push_cast <;> omega
  have ex : ∀ i j : ℤ, ∃ t ∈ W, ∀ᶠ m : ℕ in (U : Filter ℕ), f (4 * m + 1) (i - m) (j - m) = t := by
    intro i j
    refine (Ultrafilter.eventually_exists_mem_iff hW).1 ?_
    filter_upwards [big i j] with m hm
    exact ⟨_, h1 _ _ _ hm, rfl⟩
  choose g hg1 hg2 using ex
  refine ⟨g, fun i j _ => hg1 i j, fun i j _ _ => ?_, fun i j _ _ => ?_⟩
  · obtain ⟨m, a, b, c, d⟩ := ((hg2 i j).and ((hg2 i (j + 1)).and ((big i j).and (big i (j + 1))))).exists
    have e : j + 1 - (m : ℤ) = j - m + 1 := by ring
    rw [e] at b d
    rw [← a, ← b]
    exact h2 _ _ _ c d
  · obtain ⟨m, a, b, c, d⟩ := ((hg2 i j).and ((hg2 (i + 1) j).and ((big i j).and (big (i + 1) j)))).exists
    have e : i + 1 - (m : ℤ) = i - m + 1 := by ring
    rw [e] at b d
    rw [← a, ← b]
    exact h3 _ _ _ c d

/-- The system of a finite tile set is match-bounded exactly if the set does not tile the plane. -/
theorem matchBounded_iff {W : Set (Tile V H)} (hW : W.Finite) :
    MatchBounded (TileRule W) ↔ ¬ Tiles W Set.univ := by
  constructor
  · rintro ⟨c, hc⟩ hT
    exact (matchBoundedBy_iff W c).1 hc (hT.mono (Set.subset_univ _))
  · intro hn
    by_contra hb
    refine hn (tiles_plane_of_triangles hW fun m => ?_)
    have : ¬ MatchBoundedBy (TileRule W) m := fun h => hb ⟨m, h⟩
    rw [matchBoundedBy_iff, not_not] at this
    refine this.mono ?_
    rintro ⟨i, j⟩ ⟨a, b, d⟩
    exact ⟨a, b, by simp only at d ⊢; push_cast; omega⟩

end Tiles

section Undecidability

/-- The tiles of a finite list of codes `(west, north, south, east)`. -/
def tileSet (L : List (ℕ × ℕ × ℕ × ℕ)) : Set (Tile ℕ ℕ) := {t | (t.west, t.north, t.south, t.east) ∈ L}

/-- The finite list of tiles tiles the plane. This is the domino problem. -/
def TilesPlane (L : List (ℕ × ℕ × ℕ × ℕ)) : Prop := Tiles (tileSet L) Set.univ

theorem tileSet_finite (L : List (ℕ × ℕ × ℕ × ℕ)) : (tileSet L).Finite := by
  refine Set.Finite.preimage (f := fun t : Tile ℕ ℕ => (t.west, t.north, t.south, t.east)) ?_ (List.finite_toSet L)
  rintro ⟨a, b, c, d⟩ _ ⟨a', b', c', d'⟩ _ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- A finite system over the letters `0, 1, 2, …` with two letters on each side of each rule. -/
def pairSystem (R : List ((ℕ × ℕ) × (ℕ × ℕ))) : List ℕ → List ℕ → Prop :=
  fun l r => ∃ p ∈ R, l = [p.1.1, p.1.2] ∧ r = [p.2.1, p.2.2]

/-- A finite system over the letters `0, 1, 2, …`. -/
def listSystem (R : List (List ℕ × List ℕ)) : List ℕ → List ℕ → Prop := fun l r => (l, r) ∈ R

/-- The rules of a list of tiles. Even letters are colors of vertical sides, odd letters are colors of
horizontal sides. -/
def tileRules (L : List (ℕ × ℕ × ℕ × ℕ)) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  L.map fun t => ((2 * t.1, 2 * t.2.1 + 1), (2 * t.2.2.1 + 1, 2 * t.2.2.2))

theorem matchBoundedBy_tileRules (L : List (ℕ × ℕ × ℕ × ℕ)) (c : ℕ) :
    MatchBoundedBy (pairSystem (tileRules L)) c ↔ MatchBoundedBy (TileRule (tileSet L)) c := by
  constructor
  · refine MatchBoundedBy.of_map (Sum.elim (2 * ·) (2 * · + 1)) ?_
    rintro _ _ ⟨t, ht⟩
    exact ⟨_, List.mem_map_of_mem ht, by simp, by simp⟩
  · refine MatchBoundedBy.of_map (fun n => if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)) ?_
    rintro _ _ ⟨p, hp, rfl, rfl⟩
    obtain ⟨⟨w, n, s, e⟩, ht, rfl⟩ := List.mem_map.1 hp
    have a1 : ∀ k : ℕ, (2 * k) % 2 = 0 := fun k => by omega
    have a2 : ∀ k : ℕ, (2 * k) / 2 = k := fun k => by omega
    have a3 : ∀ k : ℕ, ¬ (2 * k + 1) % 2 = 0 := fun k => by omega
    have a4 : ∀ k : ℕ, (2 * k + 1) / 2 = k := fun k => by omega
    simp only [List.map_cons, List.map_nil, a1, a2, a3, a4, if_true, if_false]
    exact TileRule.mk (W := tileSet L) ⟨w, n, s, e⟩ ht

/-- The rules of a list of tiles are match-bounded exactly if the tiles do not tile the plane. -/
theorem matchBounded_tileRules (L : List (ℕ × ℕ × ℕ × ℕ)) :
    MatchBounded (pairSystem (tileRules L)) ↔ ¬ TilesPlane L := by
  rw [TilesPlane, ← matchBounded_iff (tileSet_finite L)]
  exact exists_congr fun c => matchBoundedBy_tileRules L c

theorem primrec_tileRules : Primrec tileRules := by
  refine Primrec.list_map Primrec.id ?_
  have t : Primrec fun p : List (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) => p.2 := Primrec.snd
  exact ((Primrec.nat_double.comp (Primrec.fst.comp t)).pair
      (Primrec.nat_double_succ.comp (Primrec.fst.comp (Primrec.snd.comp t)))).pair
    ((Primrec.nat_double_succ.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp t)))).pair
      (Primrec.nat_double.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp t)))))

/-- Match-boundedness is undecidable for systems with two letters on each side of each rule, by the
theorem of Berger on the domino problem. -/
theorem not_computable_matchBounded_two (berger : ¬ ComputablePred TilesPlane) :
    ¬ ComputablePred fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) => MatchBounded (pairSystem R) := by
  intro h
  have h1 : ComputablePred fun L => MatchBounded (pairSystem (tileRules L)) :=
    ComputablePred.computable_of_manyOneReducible ⟨tileRules, primrec_tileRules.to_comp, fun _ => Iff.rfl⟩ h
  have h2 : ComputablePred fun L => ¬ TilesPlane L := by
    have e : (fun L => MatchBounded (pairSystem (tileRules L))) = fun L => ¬ TilesPlane L :=
      funext fun L => propext (matchBounded_tileRules L)
    rwa [e] at h1
  have h3 := h2.not
  simp only [not_not] at h3
  exact berger h3

/-- The rules of a system with two letters on each side, as rules with lists. -/
def asLists (R : List ((ℕ × ℕ) × (ℕ × ℕ))) : List (List ℕ × List ℕ) :=
  R.map fun p => ([p.1.1, p.1.2], [p.2.1, p.2.2])

theorem listSystem_asLists (R : List ((ℕ × ℕ) × (ℕ × ℕ))) : listSystem (asLists R) = pairSystem R := by
  funext l r
  refine propext ⟨fun h => ?_, ?_⟩
  · obtain ⟨p, hp, e⟩ := List.mem_map.1 h
    simp only [Prod.mk.injEq] at e
    exact ⟨p, hp, e.1.symm, e.2.symm⟩
  · rintro ⟨p, hp, rfl, rfl⟩
    exact List.mem_map_of_mem hp

theorem primrec_asLists : Primrec asLists := by
  refine Primrec.list_map Primrec.id ?_
  have t : Primrec fun p : List ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => p.2 := Primrec.snd
  have two : ∀ {f g : List ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ}, Primrec f → Primrec g →
      Primrec fun p => [f p, g p] := fun hf hg =>
    Primrec.list_cons.comp hf (Primrec.list_cons.comp hg (Primrec.const []))
  exact (two (Primrec.fst.comp (Primrec.fst.comp t)) (Primrec.snd.comp (Primrec.fst.comp t))).pair
    (two (Primrec.fst.comp (Primrec.snd.comp t)) (Primrec.snd.comp (Primrec.snd.comp t)))

/-- Match-boundedness of finite string rewriting systems is undecidable. -/
theorem not_computable_matchBounded (berger : ¬ ComputablePred TilesPlane) :
    ¬ ComputablePred fun R : List (List ℕ × List ℕ) => MatchBounded (listSystem R) := by
  intro h
  refine not_computable_matchBounded_two berger
    (ComputablePred.computable_of_manyOneReducible ⟨asLists, primrec_asLists.to_comp, fun R => ?_⟩ h)
  rw [listSystem_asLists]

end Undecidability

end ObservationBoundary.Meta.MatchBounds
