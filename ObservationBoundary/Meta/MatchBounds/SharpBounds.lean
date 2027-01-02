/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatchBounds.Consequences
import ObservationBoundary.Meta.MatchBounds.Decision
import ObservationBoundary.Meta.MatchBounds.ExactHeights
import ObservationBoundary.Meta.MatchBounds.ForwardClosures

set_option autoImplicit false

/-!
# Sharp bounds for tile systems

The largest number of steps in a derivation from a word of length `n` is `s * (n - s)`, if the tiles tile no
square of size `s + 1`. The largest change height depends on the two rectangles with the sides `s` and
`s + 1`. One fixed regular language decides the preservation of regular languages. The least match bounds of
the rules with three letters and of the decidable cases are computed. Match-boundedness for the right sides of
forward closures is undecidable for terminating systems.
-/

namespace ObservationBoundary.Meta.MatchBounds

open Relation

/-! ### The sharp bound for the lengths of derivations -/

/-- The sum of the bounds for the diagonals. -/
theorem sum_min_diagonals (n : ℕ) : ∀ s : ℕ, 2 * s ≤ n →
    ∑ d ∈ Finset.Ico 1 n, min s (min d (n - d)) = s * (n - s)
  | 0, _ => by simp
  | s + 1, h => by
    have ih := sum_min_diagonals n s (by omega)
    have e : ∀ d ∈ Finset.Ico 1 n, min (s + 1) (min d (n - d)) =
        min s (min d (n - d)) + if d ∈ Finset.Ico (s + 1) (n - s) then 1 else 0 := by
      intro d hd
      rw [Finset.mem_Ico] at hd
      split_ifs with h1 <;> rw [Finset.mem_Ico] at h1 <;> omega
    have sub : Finset.Ico (s + 1) (n - s) ⊆ Finset.Ico 1 n := Finset.Ico_subset_Ico (by omega) (by omega)
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ih, Finset.sum_ite_mem, Finset.inter_eq_right.2 sub,
      Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show 2 * (s + 1) + m - s = s + 2 + m by omega, show 2 * (s + 1) + m - (s + 1) = s + 1 + m by omega,
      show s + 2 + m - (s + 1) = m + 1 by omega]
    ring

/-- If no square of size `s + 1` is tiled, each diagonal has at most `s` cells with steps. -/
theorem card_diagonal_le {V H : Type*} {W : Set (Tile V H)} {s : ℕ} (hs : ¬ Tiles W (square (s + 1)))
    {u v : List (V ⊕ H)} {F : ℤ → ℤ → Option (Tile V H)} (hF : Record W u v F) {c : ℤ} {T : Finset (ℤ × ℤ)}
    (mem : ∀ p ∈ T, F p.1 p.2 ≠ none ∧ p.2 - p.1 = c) : T.card ≤ s := by
  classical
  by_contra hlt
  rw [not_le] at hlt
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

/-- If no square of size `s + 1` is tiled, a derivation from a word of length `n ≥ 2 * s` has at most
`s * (n - s)` steps. -/
theorem derives_le_sharp {V H : Type*} {W : Set (Tile V H)} {s : ℕ} (hs : ¬ Tiles W (square (s + 1))) {k : ℕ}
    {w v : List (V ⊕ H)} (hw : 2 * s ≤ w.length) (h : Derives (TileRule W) k w v) : k ≤ s * (w.length - s) := by
  classical
  obtain ⟨F, hF, hk⟩ := h.record
  have e : k = (under 0 0 w \ under 0 0 v).card := by
    have := Finset.card_sdiff_add_card_eq_card hF.sub
    omega
  have hl := rise_add_across w
  have box : ∀ p ∈ under 0 0 w \ under 0 0 v, (0 : ℤ) - rise w ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧
      p.2 < (0 : ℤ) + across w := fun p hp => under_box w (Finset.mem_sdiff.1 hp).1
  have hmaps : ∀ p ∈ under 0 0 w \ under 0 0 v, (p.2 - p.1).toNat ∈ Finset.Ico 1 w.length := by
    intro p hp
    have hb := box p hp
    rw [Finset.mem_Ico]
    omega
  rw [e, Finset.card_eq_sum_card_fiberwise hmaps, ← sum_min_diagonals _ _ hw]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd := Finset.mem_Ico.1 hd
  set T := (under 0 0 w \ under 0 0 v).filter fun p => (p.2 - p.1).toNat = d with hT
  have mem : ∀ p ∈ T, p ∈ under 0 0 w \ under 0 0 v ∧ p.2 - p.1 = d := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    have hb := box p h1
    exact ⟨h1, by omega⟩
  have inj : Set.InjOn Prod.snd (T : Set (ℤ × ℤ)) := by
    intro p hp q hq hpq
    have h1 := (mem p hp).2
    have h2 := (mem q hq).2
    exact Prod.ext (by omega) hpq
  refine le_min ?_ (le_min ?_ ?_)
  · exact card_diagonal_le hs hF (c := d) fun p hp =>
      ⟨(hF.cells _ _).2 (Finset.mem_sdiff.1 (mem p hp).1), (mem p hp).2⟩
  · have := Finset.card_le_card_of_injOn (t := Finset.Ico (0 : ℤ) d) Prod.snd (fun p hp => ?_) inj
    · rwa [Int.card_Ico, sub_zero, Int.toNat_natCast] at this
    · have hb := box p (mem p hp).1
      have h2 := (mem p hp).2
      exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  · have := Finset.card_le_card_of_injOn (t := Finset.Ico ((d : ℤ) - rise w) (across w)) Prod.snd
      (fun p hp => ?_) inj
    · rw [Int.card_Ico] at this
      omega
    · have hb := box p (mem p hp).1
      have h2 := (mem p hp).2
      exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨by omega, by omega⟩)

/-- The bound `s * (n - s)` is attained. -/
theorem exists_derives_sharp (s : ℕ) : ∃ W : Set (Tile ℕ ℕ), W.Finite ∧ ¬ Tiles W (square (s + 1)) ∧
    ∀ n, 2 * s ≤ n → ∃ w v : List (ℕ ⊕ ℕ), w.length = n ∧ Derives (TileRule W) (s * (n - s)) w v := by
  refine ⟨(fun i : ℕ => (⟨0, i, i + 1, 0⟩ : Tile ℕ ℕ)) '' Set.Iio s, (Set.finite_Iio s).image _, ?_, ?_⟩
  · rintro ⟨f, h1, -, h3⟩
    have cell : ∀ i : ℕ, i ≤ s → ((i : ℤ), (0 : ℤ)) ∈ square (s + 1) := fun i hi =>
      ⟨by simp, by simp only; push_cast; omega, le_refl _, by simp only; push_cast; omega⟩
    have low : ∀ i : ℕ, i ≤ s → i ≤ (f i 0).north := by
      intro i
      induction i with
      | zero => exact fun _ => Nat.zero_le _
      | succ i ih =>
        intro hi
        have a := ih (by omega)
        obtain ⟨k, -, hk⟩ := h1 _ _ (cell i (by omega))
        have b := h3 _ _ (cell i (by omega)) (by exact_mod_cast cell (i + 1) hi)
        rw [← hk] at a b
        simp only at a b
        push_cast
        omega
    have a := low s le_rfl
    obtain ⟨k, hk, e⟩ := h1 _ _ (cell s le_rfl)
    rw [← e] at a
    exact absurd (Set.mem_Iio.1 hk) (not_lt.2 a)
  · intro n hn
    have d := derives_rectangle (R := TileRule ((fun i : ℕ => (⟨0, i, i + 1, 0⟩ : Tile ℕ ℕ)) '' Set.Iio s))
      (fun _ _ => Sum.inl 0) (fun i _ => Sum.inr i) s (n - s) fun i hi j _ =>
        TileRule.mk (⟨0, i, i + 1, 0⟩ : Tile ℕ ℕ) ⟨i, hi, rfl⟩
    refine ⟨_, _, ?_, d⟩
    simp only [edgeCol, edgeRow, List.length_append, List.length_map, List.length_reverse, List.length_range]
    omega

/-! ### The exact largest change height -/

/-- The rectangle with `r` rows and `c` columns. -/
def rectangle (r c : ℕ) : Set (ℤ × ℤ) := {p | 0 ≤ p.1 ∧ p.1 < r ∧ 0 ≤ p.2 ∧ p.2 < c}

/-- Two cells with steps span a tiled rectangle. -/
theorem tiles_rectangle_of_corners {V H : Type*} {W : Set (Tile V H)} {u v : List (V ⊕ H)}
    {F : ℤ → ℤ → Option (Tile V H)} (hF : Record W u v F) {i j : ℤ} {a b r c : ℕ} (h1 : F i j ≠ none)
    (h2 : F (i - a) (j - b) ≠ none) (hr : r = a + 1) (hc : c = b + 1) :
    Tiles W (rectangle r c) := by
  obtain ⟨t0, -⟩ := Option.ne_none_iff_exists'.1 h1
  refine hF.placed.tiles (i := i - a) (j := j - b) t0 ?_
  rintro x y ⟨a1, a2, a3, a4⟩
  simp only at a1 a2 a3 a4
  have key := hF.convex h1 h2 (x := (a - x).toNat) (y := (b - y).toNat) (by omega) (by omega)
  rwa [show i - ((a - x).toNat : ℤ) = i - a + x by omega,
    show j - ((b - y).toNat : ℤ) = j - b + y by omega] at key

/-- The colors of the edges of a tiled rectangle. -/
theorem exists_edges_rectangle {V H : Type*} {W : Set (Tile V H)} {r c : ℕ} (h : Tiles W (rectangle r c)) :
    ∃ (P : ℕ → ℕ → V) (Q : ℕ → ℕ → H), ∀ i < r, ∀ j < c,
      TileRule W [.inl (P i j), .inr (Q i j)] [.inr (Q (i + 1) j), .inl (P i (j + 1))] := by
  obtain ⟨f, h1, h2, h3⟩ := h
  have mem : ∀ i j : ℕ, i < r → j < c → ((i : ℤ), (j : ℤ)) ∈ rectangle r c := fun i j hi hj =>
    ⟨by simp, by simpa using hi, by simp, by simpa using hj⟩
  refine ⟨fun i j => if j = 0 then (f i 0).west else (f i ((j : ℤ) - 1)).east,
    fun i j => if i = 0 then (f 0 j).north else (f ((i : ℤ) - 1) j).south, fun i hi j hj => ?_⟩
  have e1 : (if j = 0 then (f i 0).west else (f i ((j : ℤ) - 1)).east) = (f i j).west := by
    split_ifs with h0
    · subst h0; rfl
    · have m1 := mem i (j - 1) hi (by omega)
      have m2 := mem i j hi hj
      rw [show ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 by omega] at m1
      have := h2 i ((j : ℤ) - 1) m1 (by rwa [sub_add_cancel])
      rwa [sub_add_cancel] at this
  have e2 : (if i = 0 then (f 0 j).north else (f ((i : ℤ) - 1) j).south) = (f i j).north := by
    split_ifs with h0
    · subst h0; rfl
    · have m1 := mem (i - 1) j (by omega) hj
      have m2 := mem i j hi hj
      rw [show ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 by omega] at m1
      have := h3 ((i : ℤ) - 1) j m1 (by rwa [sub_add_cancel])
      rwa [sub_add_cancel] at this
  simp only [e1, e2, Nat.succ_ne_zero, if_false, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  exact TileRule.mk (f i j) (h1 _ _ (mem i j hi hj))

/-- The derivation that fills a rectangle ends with the change heights of its south and its east side. -/
theorem fill_rectangle {V H : Type*} {W : Set (Tile V H)} {r c : ℕ} (h : Tiles W (rectangle r c)) :
    ∃ (P : ℕ → ℕ → V) (Q : ℕ → ℕ → H) (w : List (V ⊕ H)), ReflTransGen (CStep (TileRule W)) (start w)
      (edgeRow (fun i j => (Sum.inr (Q i j), heightH i j)) r c ++
        edgeCol (fun i j => (Sum.inl (P i j), heightV i j)) r c) := by
  obtain ⟨P, Q, hr⟩ := exists_edges_rectangle h
  let A : ℕ → ℕ → (V ⊕ H) × ℕ := fun i j => (.inl (P i j), heightV i j)
  let B : ℕ → ℕ → (V ⊕ H) × ℕ := fun i j => (.inr (Q i j), heightH i j)
  let R : HWord (V ⊕ H) → HWord (V ⊕ H) → Prop := fun l r' =>
    ∃ i < r, ∃ j < c, l = [A i j, B i j] ∧ r' = [B (i + 1) j, A i (j + 1)]
  have h1 : Derives R (r * c) _ _ := derives_rectangle A B r c fun i hi j hj => ⟨i, hi, j, hj, rfl, rfl⟩
  have h2 : ReflTransGen (CStep (TileRule W)) (edgeCol A r 0 ++ edgeRow B 0 c)
      (edgeRow B r c ++ edgeCol A r c) := by
    refine ReflTransGen.mono ?_ h1.reach
    rintro _ _ ⟨⟨i, hi, j, hj, rfl, rfl⟩, x, y⟩
    have := CStep.mk (hr i hi j hj) rfl x [A i j, B i j] y rfl
    simpa [A, B, heightV_succ, heightH_succ] using this
  have e : edgeCol A r 0 ++ edgeRow B 0 c =
      start (edgeCol (fun i j => (Sum.inl (P i j) : V ⊕ H)) r 0 ++ edgeRow (fun i j => Sum.inr (Q i j)) 0 c) := by
    simp [start, edgeCol, edgeRow, A, B, heightV, heightH, Function.comp_def]
  rw [e] at h2
  exact ⟨P, Q, _, h2⟩

/-- Each letter has the height of the south side or of the east side of a cell. -/
theorem Carries.south_or_east {V H : Type*} {F : ℤ → ℤ → Option (Tile V H)} (w : HWord (V ⊕ H)) :
    ∀ a b : ℤ, Carries F a b w → ∀ z ∈ w, ∃ i j, SouthHeight F i j z.2 ∨ EastHeight F i j z.2 := by
  induction w with
  | nil => intro a b _ z hz; simp at hz
  | cons z w ih =>
    intro a b hf z' hz'
    obtain ⟨c | c, h⟩ := z
    · rcases List.mem_cons.1 hz' with rfl | hz'
      · exact ⟨_, _, Or.inr hf.1⟩
      · exact ih _ _ hf.2 z' hz'
    · rcases List.mem_cons.1 hz' with rfl | hz'
      · exact ⟨_, _, Or.inl hf.1⟩
      · exact ih _ _ hf.2 z' hz'

/-- Let `s ≥ 1` be the size of the largest tiled square. The bound `2 * s` for the change heights is not the
least one exactly if neither rectangle with the sides `s` and `s + 1` is tiled. The number `2 * s - 1` is
always reached. -/
theorem changeBoundedBy_pred_iff {V H : Type*} {W : Set (Tile V H)} {s : ℕ} (hs : 1 ≤ s)
    (h : ¬ Tiles W (square (s + 1))) :
    ChangeBoundedBy (TileRule W) (2 * s - 1) ↔
      ¬ Tiles W (rectangle s (s + 1)) ∧ ¬ Tiles W (rectangle (s + 1) s) := by
  constructor
  · intro hb
    refine ⟨fun hT => ?_, fun hT => ?_⟩
    · obtain ⟨P, Q, w, hw⟩ := fill_rectangle hT
      have := hb w _ hw (Sum.inr (Q s s), heightH s s)
        (List.mem_append_left _ (List.mem_map.2 ⟨s, List.mem_range.2 (by omega), rfl⟩))
      simp only [heightH, le_refl, if_true] at this
      omega
    · obtain ⟨P, Q, w, hw⟩ := fill_rectangle hT
      have := hb w _ hw (Sum.inl (P s s), heightV s s)
        (List.mem_append_right _ (List.mem_map.2 ⟨s, List.mem_reverse.2 (List.mem_range.2 (by omega)), rfl⟩))
      simp only [heightV, le_refl, if_true] at this
      omega
  · rintro ⟨h1, h2⟩ w v hv z hz
    by_contra hlt
    have top : z.2 = 2 * s := by
      have := changeBoundedBy_of_square h w v hv z hz
      omega
    obtain ⟨F, hF, hC⟩ := exists_carries hv
    obtain ⟨i, j, hS | hE⟩ := Carries.south_or_east v 0 0 hC z hz
    · have a := hS.1 0 (by omega)
      have b := hS.2 (s - 1) (by omega)
      rw [Nat.cast_zero, sub_zero, sub_zero] at a
      rw [show j - ((s - 1 : ℕ) : ℤ) - 1 = j - (s : ℕ) by omega] at b
      exact h1 (tiles_rectangle_of_corners hF a b (by omega) rfl)
    · have a := hE.1 0 (by omega)
      have b := hE.2 (s - 1) (by omega)
      rw [Nat.cast_zero, sub_zero, sub_zero] at a
      rw [show i - ((s - 1 : ℕ) : ℤ) - 1 = i - (s : ℕ) by omega] at b
      exact h2 (tiles_rectangle_of_corners hF a b rfl (by omega))

/-! ### One fixed language for the preservation of regular languages -/

/-- If the set tiles the plane, the words that are reachable from the alternating words are not regular. -/
theorem not_isRegular_reachable_alternating {V H : Type*} {W : Set (Tile V H)} (h : Tiles W Set.univ) :
    ¬ Language.IsRegular ({v | ∃ w ∈ (alternating V H).accepts, ReflTransGen (Step (TileRule W)) w v} :
      Language (V ⊕ H)) := by
  rintro ⟨σ, _, M, hM⟩
  obtain ⟨f, h1, h2, h3⟩ := h
  -- Each reachable word has as many letters of `V` as letters of `H`.
  have count : ∀ v ∈ M.accepts, v.countP Sum.isLeft = v.countP Sum.isRight := by
    intro v hv
    rw [hM] at hv
    obtain ⟨w, hw, hr⟩ := hv
    have e := (alternating_count w).1 hw
    clear hw
    induction hr with
    | refl => exact e
    | tail _ st ih => rw [(countP_step st).1, (countP_step st).2]; exact ih
  -- The tiled triangles give reachable words `u ++ v` of all lengths.
  have word : ∀ m : ℕ, ∃ u : List H, ∃ v : List V, u.length = m ∧ v.length = m ∧
      u.map Sum.inr ++ v.map Sum.inl ∈ M.accepts := by
    intro m
    refine ⟨(List.range m).map fun k : ℕ => (f 0 k).south,
      (List.range m).map fun k : ℕ => (f (-k) ((m : ℤ) - 1)).east, by simp, by simp, ?_⟩
    rw [hM]
    refine ⟨(List.range m).flatMap (fun k : ℕ => [Sum.inl (f (-k) k).west, Sum.inr (f (-k) k).north]), ?_, ?_⟩
    · have a := alternating_staircase ((List.range m).map fun k : ℕ => f (-k) k)
      rw [List.flatMap_map] at a
      exact a
    · have d := derive_triangle (W := W) m f (fun i j => h1 i j trivial) (fun i j => h2 i j trivial trivial)
        (fun i j => h3 i j trivial trivial) [] []
      simpa [List.map_map, Function.comp_def] using d
  choose u v hu hv hmem using word
  -- Two words over `H` of different lengths lead to the same state.
  obtain ⟨m, m', hne, e⟩ : ∃ m m', m ≠ m' ∧ M.eval ((u m).map Sum.inr) = M.eval ((u m').map Sum.inr) :=
    Finite.exists_ne_map_eq_of_infinite fun m => M.eval ((u m).map Sum.inr)
  have mix : (u m').map Sum.inr ++ (v m).map Sum.inl ∈ M.accepts := by
    have a := hmem m
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at a ⊢
    rw [DFA.eval] at e
    rwa [← e]
  have c := count _ mix
  simp [List.countP_append, List.countP_map, Function.comp_def] at c
  rw [hv, hu] at c
  exact hne c

/-- The set of the words that are reachable from the words with alternating letters of `V` and `H` is regular
exactly if the finite tile set does not tile the plane. -/
theorem reachable_alternating_regular_iff {V H : Type*} {W : Set (Tile V H)} (hW : W.Finite)
    (known : MatchBounded (TileRule W) → PreservesRegular (TileRule W)) :
    Language.IsRegular ({v | ∃ w ∈ (alternating V H).accepts, Relation.ReflTransGen (Step (TileRule W)) w v} :
      Language (V ⊕ H)) ↔ ¬ Tiles W Set.univ :=
  ⟨fun hr hT => not_isRegular_reachable_alternating hT hr, fun hn =>
    known ((matchBounded_iff hW).2 hn) _ ⟨Fin 3, inferInstance, alternating V H, rfl⟩⟩

/-! ### The least match bounds of the other systems -/

/-- The system with rules of three letters has exactly twice the least match bound. -/
theorem isLeast_splitRule {V H : Type*} {W : Set (Tile V H)} {c : ℕ}
    (h : IsLeast {b | MatchBoundedBy (TileRule W) b} c) : IsLeast {b | MatchBoundedBy (SplitRule W) b} (2 * c) := by
  refine ⟨matchBoundedBy_splitRule h.1, fun b hb => ?_⟩
  by_contra hlt
  have hb' : MatchBoundedBy (SplitRule W) (2 * (c - 1) + 1) := fun w v hv z hz =>
    (hb w v hv z hz).trans (by omega)
  have := h.2 (matchBoundedBy_of_splitRule hb')
  omega

/-- In the decidable cases a match bound `c` gives an empty level `c + 1`. -/
theorem level_eq_empty_of_matchBoundedBy {α : Type*} {R : List α → List α → Prop} (h0 : ∀ l r, R l r → l ≠ [])
    (h : (∀ l r, R l r → l.length = 1) ∨ (∀ l r, R l r → r.length ≤ 1) ∨ Subsingleton α) {c : ℕ}
    (hc : MatchBoundedBy R c) : level R (c + 1) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun a ha => ?_
  rcases h with h | h | h
  · obtain ⟨w, v, hv, k, hk, hm⟩ := reach_of_single h _ a ha
    have := hc w v hv _ hm
    simp only at this
    omega
  · obtain ⟨w, k, hk, hv⟩ := reach_of_short h0 h _ a ha
    have := hc w _ hv (a, k) (by simp)
    simp only at this
    omega
  · obtain ⟨l, r, rule, -, har⟩ := ha
    obtain ⟨w, v, hv, hne, hh⟩ := reach_of_subsingleton rule (h0 l r rule) (List.ne_nil_of_mem har) (c + 1)
    obtain ⟨z, v', rfl⟩ := List.exists_cons_of_ne_nil hne
    have := hc w _ hv z List.mem_cons_self
    rw [hh z List.mem_cons_self] at this
    omega

/-- In the decidable cases the number of the nonempty rounds gives the least match bound. -/
theorem isLeast_rounds {R : List (List ℕ × List ℕ)} (hR : ∀ p ∈ R, p.1 ≠ [])
    (cases : (∀ p ∈ R, p.1.length = 1) ∨ (∀ p ∈ R, p.2.length ≤ 1) ∨ ∃ a, ∀ p ∈ R, ∀ b ∈ p.1 ++ p.2, b = a) {k : ℕ}
    (h : k = 0 ∨ roundLetters R k ≠ []) (h' : roundLetters R (k + 1) = []) :
    IsLeast {c | MatchBoundedBy (listSystem R) c} k := by
  constructor
  · refine matchBoundedBy_of_level (Set.eq_empty_iff_forall_notMem.2 fun a ha => ?_)
    have own : a ∈ ruleLetters R := by
      obtain ⟨l, r, rule, -, har⟩ := ha
      exact right_mem_ruleLetters rule har
    have key := mem_roundLetters_of_level _ a own ha
    rw [h'] at key
    simp at key
  · intro c hc
    by_contra hlt
    rw [not_le] at hlt
    have hne : roundLetters R k ≠ [] := h.resolve_left (by omega)
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨_, key⟩ := mem_level_of_roundLetters _ a ha
    have key := level_le _ (Nat.succ_le_of_lt hlt) key
    have own : MatchBoundedBy (ownSystem R) c := MatchBoundedBy.of_map Subtype.val (fun _ _ h => h) hc
    have left : ∀ l r, ownSystem R l r → l ≠ [] := by
      rintro _ r rule rfl
      exact hR _ rule rfl
    have cases3 : (∀ l r, ownSystem R l r → l.length = 1) ∨ (∀ l r, ownSystem R l r → r.length ≤ 1) ∨
        Subsingleton {a // a ∈ ruleLetters R} := by
      rcases cases with h | h | ⟨a, h⟩
      · exact Or.inl fun l r rule => by simpa using h _ rule
      · exact Or.inr (Or.inl fun l r rule => by simpa using h _ rule)
      · have same : ∀ x ∈ ruleLetters R, x = a := by
          intro x hx
          obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
          exact h p hp x hx
        exact Or.inr (Or.inr ⟨fun x y => Subtype.ext ((same _ x.2).trans (same _ y.2).symm)⟩)
    rw [level_eq_empty_of_matchBoundedBy left cases3 own] at key
    exact key

/-! ### Right sides of forward closures for terminating systems -/

/-- A step of the extended system removes a letter `1`, or it keeps their number and is a step of the system. -/
theorem step_extendPairs {R : List ((ℕ × ℕ) × (ℕ × ℕ))} {u v : List ℕ}
    (st : Step (pairSystem (extendPairs R)) u v) : v.count 1 < u.count 1 ∨
      v.count 1 = u.count 1 ∧ Step (pairSystem R) (u.map (· - 2)) (v.map (· - 2)) := by
  obtain ⟨⟨q, hq, rfl, rfl⟩, x, y⟩ := st
  rcases List.mem_append.1 hq with hq | hq
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    refine Or.inr ⟨by simp [List.count_append], ?_⟩
    have := Step.mk (R := pairSystem R) ⟨q', hq', rfl, rfl⟩ (x.map (· - 2)) (y.map (· - 2))
    simpa using this
  · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hq
    exact Or.inl (by simp [List.count_append])

/-- The extended system terminates if the system terminates. -/
theorem terminates_extendPairs {R : List ((ℕ × ℕ) × (ℕ × ℕ))} (h : Terminates (pairSystem R)) :
    Terminates (pairSystem (extendPairs R)) := by
  have key : ∀ m : ℕ, ∀ f : ℕ → List ℕ, (∀ n, Step (pairSystem (extendPairs R)) (f n) (f (n + 1))) →
      (f 0).count 1 = m → False := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro f hf h0
      have anti : ∀ n, (f n).count 1 ≤ (f 0).count 1 := by
        intro n
        induction n with
        | zero => exact le_rfl
        | succ n hn =>
          rcases step_extendPairs (hf n) with a | a
          · omega
          · omega
      by_cases all : ∀ n, Step (pairSystem R) ((f n).map (· - 2)) ((f (n + 1)).map (· - 2))
      · exact h ⟨fun n => (f n).map (· - 2), all⟩
      · push_neg at all
        obtain ⟨n, hn⟩ := all
        have lt := (step_extendPairs (hf n)).resolve_right fun a => hn a.2
        have le := anti n
        exact ih ((f (n + 1)).count 1) (by omega) (fun i => f (n + 1 + i)) (fun i => hf (n + 1 + i)) rfl
  rintro ⟨f, hf⟩
  exact key _ f hf rfl

/-- The system of a list of tiles terminates. -/
theorem terminates_pairSystem_tileRules (L : List (ℕ × ℕ × ℕ × ℕ)) : Terminates (pairSystem (tileRules L)) := by
  refine terminates_of_measure (fun w => inversions (w.map fun n => decide (n % 2 = 0))) ?_
  rintro _ _ ⟨⟨q, hq, rfl, rfl⟩, x, y⟩
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hq
  have a1 : ∀ k : ℕ, decide (2 * k % 2 = 0) = true := fun k => decide_eq_true (by omega)
  have a2 : ∀ k : ℕ, decide ((2 * k + 1) % 2 = 0) = false := fun k => decide_eq_false (by omega)
  simp only [List.map_append, List.map_cons, List.map_nil, a1, a2]
  rw [inversions_exchange]
  exact Nat.lt_succ_self _

/-- Match-boundedness for the right sides of forward closures is undecidable for terminating systems. -/
theorem matchBounded_rfc_undecidableOn (berger : ¬ ComputablePred TilesPlane) :
    UndecidableOn (fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) => Terminates (pairSystem R))
      (fun R => MatchBoundedOn (pairSystem R) {w | RFC (pairSystem R) w}) :=
  undecidableOn_of_tiles berger (primrec_extendPairs.comp primrec_tileRules).to_comp
    (fun L => terminates_extendPairs (terminates_pairSystem_tileRules L))
    fun L => (matchBoundedOn_rfc_extendPairs _).trans (matchBounded_tileRules L)

/-- The same is true for the method with the end marker. -/
theorem matchBounded_marked_undecidableOn (berger : ¬ ComputablePred TilesPlane) :
    UndecidableOn (fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) => Terminates (pairSystem R))
      (fun R => MatchBoundedOn (Marked (pairSystem R)) (markedStarts (pairSystem R))) :=
  undecidableOn_of_tiles berger (primrec_extendPairs.comp primrec_tileRules).to_comp
    (fun L => terminates_extendPairs (terminates_pairSystem_tileRules L))
    fun L => (matchBoundedOn_marked_extendPairs _).trans (matchBounded_tileRules L)

/-! ### The exact least match bounds of the extended system -/

/-- A step stays a step if all heights are larger by one. -/
theorem MStep.raise {α : Type*} {R : List α → List α → Prop} {u v : HWord α} (st : MStep R u v) :
    MStep R (u.map (Prod.map id (· + 1))) (v.map (Prod.map id (· + 1))) := by
  obtain ⟨rule, x, s, y, letters, m, mem, least⟩ := st
  have hs : (s.map (Prod.map id (· + 1))).map Prod.snd = (s.map Prod.snd).map (· + 1) := by
    simp [List.map_map, Function.comp_def]
  have st := MStep.mk rule (x.map (Prod.map id (· + 1))) (s.map (Prod.map id (· + 1)))
    (y.map (Prod.map id (· + 1))) (by rw [← letters]; simp [List.map_map, Function.comp_def]) (m + 1)
    (hs ▸ List.mem_map_of_mem mem) (fun n hn => by
      rw [hs] at hn
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
      exact Nat.succ_le_succ (least k hk))
  simpa [List.map_map, Function.comp_def] using st

/-- The rules `p a → x p` lead from `s p a ⋯ a` to `s u p`, where all letters of `u` have the height one. -/
theorem reach_ones {α β : Type*} {T : List β → List β → Prop} {ι : α → β} {p a : β}
    (hnew : ∀ x, T [p, a] [ι x, p]) : ∀ (u : List α) (s : HWord β) (h : ℕ), ∃ k,
      ReflTransGen (MStep T) (s ++ (p, h) :: start (List.replicate u.length a))
        (s ++ u.map (fun x => (ι x, 1)) ++ [(p, k)])
  | [], s, h => ⟨h, by simpa [start] using ReflTransGen.refl⟩
  | x :: u, s, h => by
    have st := MStep.mk (hnew x) s [(p, h), (a, 0)] (start (List.replicate u.length a)) rfl 0
      (by simp) (by simp)
    obtain ⟨k, reach⟩ := reach_ones hnew u (s ++ [(ι x, 1)]) 1
    refine ⟨k, ReflTransGen.head (b := s ++ [(ι x, 1)] ++ (p, 1) :: start (List.replicate u.length a)) ?_
      (by simpa using reach)⟩
    simpa [start, List.replicate_succ] using st

/-- Let `c` be the least match bound of `R`. With the rules `p a → x p` the words `s p a ⋯ a` lead to a height
of at least `c + 1`. -/
theorem succ_le_of_new_rules {α β : Type*} [Nonempty α] {R : List α → List α → Prop} {T : List β → List β → Prop}
    {ι : α → β} {p a : β} (hold : ∀ l r, R l r → T (l.map ι) (r.map ι)) (hnew : ∀ x, T [p, a] [ι x, p]) {c b : ℕ}
    (h : IsLeast {b | MatchBoundedBy R b} c) (s : List β)
    (hb : ∀ k, ∀ v : HWord β, ReflTransGen (MStep T) (start (s ++ p :: List.replicate k a)) v → ∀ z ∈ v, z.2 ≤ b) :
    c + 1 ≤ b := by
  have ones : ∀ w : List α, ∃ k, ReflTransGen (MStep T) (start (s ++ p :: List.replicate w.length a))
      (start s ++ w.map (fun x => (ι x, 1)) ++ [(p, k)]) := by
    intro w
    obtain ⟨k, reach⟩ := reach_ones hnew w (start s) 0
    exact ⟨k, by simpa [start] using reach⟩
  obtain ⟨x⟩ := ‹Nonempty α›
  obtain ⟨k, reach⟩ := ones [x]
  have pos : 1 ≤ b := hb _ _ reach (ι x, 1) (by simp)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' pos
  refine Nat.succ_le_succ (h.2 fun w v hv z hz => ?_)
  have high := ReflTransGen.lift (List.map (Prod.map id (· + 1))) (fun _ _ st => MStep.raise st) hv
  have key := ReflTransGen.lift (List.map (Prod.map ι id)) (fun _ _ st => MStep.map ι hold st) high
  have e : ((start w).map (Prod.map id (· + 1))).map (Prod.map ι id) = w.map fun x => (ι x, 1) := by
    simp [start, List.map_map, Function.comp_def]
  rw [e] at key
  obtain ⟨k, reach⟩ := ones w
  have := hb _ _ (reach.trans (reach_context key (start s) [(p, k)])) (ι z.1, z.2 + 1)
    (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (f := Prod.map ι id) (List.mem_map_of_mem (f := Prod.map id (· + 1)) hz))))
  exact Nat.le_of_succ_le_succ this

/-- The least match bound of the extended system is larger by one. -/
theorem isLeast_extended {α : Type*} [Nonempty α] {R : List α → List α → Prop} {c : ℕ}
    (h : IsLeast {b | MatchBoundedBy R b} c) : IsLeast {b | MatchBoundedBy (Extended R) b} (c + 1) := by
  constructor
  · refine matchBoundedBy_of_new_rules (fun x => some (some x)) Option.join none (some none)
      (fun _ => rfl) rfl rfl (by simp) (fun l r rule => ?_) h.1
    cases rule with
    | old rule => exact Or.inl ⟨_, _, rule, rfl, rfl⟩
    | new x => exact Or.inr ⟨x, rfl, rfl⟩
  · intro b hb
    exact succ_le_of_new_rules (T := Extended R) (ι := fun x => some (some x)) (fun _ _ rule => Extended.old rule)
      Extended.new h [] fun k v hv => hb _ v hv

/-- The right sides of forward closures of the extended system do not contain the letter `a`. -/
theorem RFC.notMem_extended {α : Type*} {R : List α → List α → Prop} {w : List (Option (Option α))}
    (h : RFC (Extended R) w) : some none ∉ w := by
  have right : ∀ l r, Extended R l r → some none ∉ r := by
    intro l r rule
    cases rule <;> simp
  induction h with
  | rule rule => exact right _ _ rule
  | inside rule x y _ ih =>
    have := right _ _ rule
    simp only [List.mem_append, not_or] at ih ⊢
    exact ⟨⟨ih.1.1, this⟩, ih.2⟩
  | extend rule _ _ x _ ih =>
    have := right _ _ rule
    simp only [List.mem_append, not_or] at ih ⊢
    exact ⟨ih.1, this⟩

/-- From a word without the letter `a` the extended system reaches no height above a match bound of `R`. -/
theorem extended_le_of_notMem {α : Type*} {R : List α → List α → Prop} {c : ℕ} (h : MatchBoundedBy R c)
    {w : List (Option (Option α))} (hw : some none ∉ w) {v : HWord (Option (Option α))}
    (hv : ReflTransGen (MStep (Extended R)) (start w) v) : ∀ z ∈ v, z.2 ≤ c := by
  have inv : some none ∉ v.map Prod.fst ∧
      ReflTransGen (MStep (someRules R)) (start (w.map Option.join)) (v.map (Prod.map Option.join id)) := by
    induction hv with
    | refl =>
      refine ⟨by simpa [start, List.map_map, Function.comp_def] using hw, ?_⟩
      have e : (start w).map (Prod.map Option.join id) = start (w.map Option.join) := by
        simp [start, List.map_map, Function.comp_def]
      rw [e]
    | tail _ st ih =>
      obtain ⟨no, reach⟩ := ih
      obtain ⟨rule, x, u, y, letters, m, mem, least⟩ := st
      cases rule with
      | @old l r rule =>
        constructor
        · simp only [List.map_append, List.mem_append, not_or] at no ⊢
          exact ⟨⟨no.1.1, by simp⟩, no.2⟩
        · refine reach.tail ?_
          have hs : (u.map (Prod.map Option.join id)).map Prod.snd = u.map Prod.snd := by
            simp [List.map_map, Function.comp_def]
          have hu : (u.map (Prod.map Option.join id)).map Prod.fst = l.map some := by
            have : (u.map (Prod.map Option.join id)).map Prod.fst = (u.map Prod.fst).map Option.join := by
              simp [List.map_map, Function.comp_def]
            rw [this, letters]
            simp [List.map_map, Function.comp_def]
          have st := MStep.mk (R := someRules R) ⟨l, r, rule, rfl, rfl⟩ (x.map (Prod.map Option.join id)) _
            (y.map (Prod.map Option.join id)) hu m (hs ▸ mem) (hs ▸ least)
          simpa [List.map_map, Function.comp_def] using st
      | new k =>
        refine absurd ?_ no
        rw [List.map_append, List.map_append, letters]
        simp
  intro z hz
  exact matchBoundedBy_someRules h _ _ inv.2 _ (List.mem_map_of_mem (f := Prod.map Option.join id) hz)

/-- For the right sides of forward closures of the extended system the least bound is the same. -/
theorem isLeast_extended_rfc {α : Type*} {R : List α → List α → Prop} {c : ℕ}
    (h : IsLeast {b | MatchBoundedBy R b} c) :
    IsLeast {b | ∀ w, RFC (Extended R) w → ∀ v : HWord (Option (Option α)),
      Relation.ReflTransGen (MStep (Extended R)) (start w) v → ∀ a ∈ v, a.2 ≤ b} c := by
  refine ⟨fun w hw v hv => extended_le_of_notMem h.1 hw.notMem_extended hv, fun b hb => h.2 fun w v hv => ?_⟩
  exact bound_of_rfc (T := Extended R) (ι := fun x => some (some x)) (p := none) (a := some none)
    (P := fun _ => True) (fun _ _ rule => Extended.old rule) (fun x _ => Extended.new x) hb w
    (fun _ _ => trivial) v hv

/-- For the system with the end marker the least bound is larger by one. -/
theorem isLeast_extended_marked {α : Type*} [Nonempty α] {R : List α → List α → Prop} {c : ℕ}
    (h : IsLeast {b | MatchBoundedBy R b} c) :
    IsLeast {b | ∀ w ∈ markedStarts (Extended R), ∀ v : HWord (Option (Option (Option α))),
      Relation.ReflTransGen (MStep (Marked (Extended R))) (start w) v → ∀ a ∈ v, a.2 ≤ b} (c + 1) := by
  refine ⟨fun w _ v hv => matchBoundedBy_marked (isLeast_extended h).1 w v hv, fun b hb => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty α›
  refine succ_le_of_new_rules (T := Marked (Extended R)) (ι := fun x => some (some (some x))) (p := some none)
    (a := none) (fun l r rule => ?_) (fun x => ?_) h [some (some (some x))] fun k v hv => hb _ ?_ v hv
  · simpa [List.map_map, Function.comp_def] using Marked.old (Extended.old rule)
  · exact Marked.cut (l₁ := [none]) (l₂ := [some none]) (Extended.new x) (by simp) (by simp)
  · exact ⟨_, _, k, Extended.new x, rfl⟩

end ObservationBoundary.Meta.MatchBounds
