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
# Inverse systems and regular languages of tile systems

The inverse of the system of a tile set is, up to an exchange of the letters, the system of the turned tile
set. So inverse match-boundedness is undecidable. The system of a tile set that tiles the plane does not
preserve regular languages: it reaches, from the words that alternate between `V` and `H`, words `u v` with
`u` over `H` and `v` over `V` of every length, and such a word always has `|u| = |v|`.
-/

/-- The tile set of the inverse system: the tiles `(s, e, w, n)` for the tiles `(w, n, s, e)` of `W`. -/
def turned (W : Set (Tile V H)) : Set (Tile H V) := {t | (⟨t.south, t.east, t.west, t.north⟩ : Tile V H) ∈ W}

/-- A tiling of the plane with `W`, reflected in the antidiagonal, is a tiling with the turned set. -/
theorem tiles_turned {W : Set (Tile V H)} (h : Tiles W Set.univ) : Tiles (turned W) Set.univ := by
  obtain ⟨f, h1, h2, h3⟩ := h
  refine ⟨fun i j => ⟨(f (-j) (-i)).south, (f (-j) (-i)).east, (f (-j) (-i)).west, (f (-j) (-i)).north⟩,
    fun i j _ => h1 (-j) (-i) trivial, fun i j _ _ => ?_, fun i j _ _ => ?_⟩
  · have e := h3 (-(j + 1)) (-i) trivial trivial
    rw [show -(j + 1) + 1 = -j by ring] at e
    exact e.symm
  · have e := h2 (-j) (-(i + 1)) trivial trivial
    rw [show -(i + 1) + 1 = -i by ring] at e
    exact e.symm

/-- The turned set tiles the plane exactly if `W` does. The turned set of the turned set is `W` itself. -/
theorem tiles_turned_iff (W : Set (Tile V H)) : Tiles (turned W) Set.univ ↔ Tiles W Set.univ :=
  ⟨fun h => tiles_turned h, tiles_turned⟩

/-- A rule of the turned set is, after the exchange of the letters, a rule of the inverse system. -/
theorem inverse_of_turned_rule (W : Set (Tile V H)) {l r : List (H ⊕ V)} (h : TileRule (turned W) l r) :
    inverse (TileRule W) (l.map Sum.swap) (r.map Sum.swap) := by
  obtain ⟨t, ht⟩ := h
  exact TileRule.mk (W := W) ⟨t.south, t.east, t.west, t.north⟩ ht

/-- A rule of the inverse system is, after the exchange of the letters, a rule of the turned set. -/
theorem turned_of_inverse_rule (W : Set (Tile V H)) {l r : List (V ⊕ H)} (h : inverse (TileRule W) l r) :
    TileRule (turned W) (l.map Sum.swap) (r.map Sum.swap) := by
  obtain ⟨t, ht⟩ := h
  exact TileRule.mk (W := turned W) ⟨t.south, t.east, t.west, t.north⟩ ht

/-- The inverse system and the system of the turned set have the same match bounds. -/
theorem matchBoundedBy_inverse_iff (W : Set (Tile V H)) (c : ℕ) :
    MatchBoundedBy (inverse (TileRule W)) c ↔ MatchBoundedBy (TileRule (turned W)) c :=
  ⟨MatchBoundedBy.of_map Sum.swap fun _ _ h => inverse_of_turned_rule W h,
    MatchBoundedBy.of_map Sum.swap fun _ _ h => turned_of_inverse_rule W h⟩

/-- The inverse system and the system of the turned set have the same bounds of change heights. -/
theorem changeBoundedBy_inverse_iff (W : Set (Tile V H)) (c : ℕ) :
    ChangeBoundedBy (inverse (TileRule W)) c ↔ ChangeBoundedBy (TileRule (turned W)) c :=
  ⟨ChangeBoundedBy.of_map Sum.swap fun _ _ h => inverse_of_turned_rule W h,
    ChangeBoundedBy.of_map Sum.swap fun _ _ h => turned_of_inverse_rule W h⟩

/-- The turned set of a finite tile set is finite. -/
theorem turned_finite {W : Set (Tile V H)} (hW : W.Finite) : (turned W).Finite := by
  refine Set.Finite.preimage (f := fun t : Tile H V => (⟨t.south, t.east, t.west, t.north⟩ : Tile V H)) ?_ hW
  rintro ⟨a, b, c, d⟩ _ ⟨a', b', c', d'⟩ _ h
  simp only [Tile.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The inverse system of a finite tile set is match-bounded exactly if the set does not tile the plane. -/
theorem matchBounded_inverse_iff {W : Set (Tile V H)} (hW : W.Finite) :
    MatchBounded (inverse (TileRule W)) ↔ ¬ Tiles W Set.univ := by
  rw [← tiles_turned_iff, ← matchBounded_iff (turned_finite hW)]
  exact exists_congr fun c => matchBoundedBy_inverse_iff W c

/-- A system is the inverse of the system whose rules have their sides exchanged. -/
theorem inverse_pairSystem_swap (R : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    inverse (pairSystem (R.map Prod.swap)) = pairSystem R := by
  funext l r
  refine propext ⟨?_, ?_⟩
  · rintro ⟨p, hp, hr, hl⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ⟨q, hq, hl, hr⟩
  · rintro ⟨p, hp, hl, hr⟩
    exact ⟨p.swap, List.mem_map_of_mem hp, hr, hl⟩

theorem primrec_map_swap : Primrec fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) => R.map Prod.swap := by
  refine Primrec.list_map Primrec.id ?_
  have t : Primrec fun p : List ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => p.2 := Primrec.snd
  exact (Primrec.snd.comp t).pair (Primrec.fst.comp t)

/-- Inverse match-boundedness is undecidable, by the theorem of Berger on the domino problem. -/
theorem not_computable_matchBounded_inverse (berger : ¬ ComputablePred TilesPlane) :
    ¬ ComputablePred fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) => MatchBounded (inverse (pairSystem R)) := by
  intro h
  refine not_computable_matchBounded_two berger
    (ComputablePred.computable_of_manyOneReducible ⟨_, primrec_map_swap.to_comp, fun R => ?_⟩ h)
  rw [inverse_pairSystem_swap]

/-- One step at each tile of a staircase, without heights. -/
theorem step_layer {W : Set (Tile V H)} (ts : List (Tile V H)) (hts : ∀ t ∈ ts, t ∈ W) :
    ∀ x y : List (V ⊕ H), ReflTransGen (Step (TileRule W))
      (x ++ ts.flatMap (fun t => [Sum.inl t.west, Sum.inr t.north]) ++ y)
      (x ++ ts.flatMap (fun t => [Sum.inr t.south, Sum.inl t.east]) ++ y) := by
  induction ts with
  | nil => intro x y; exact ReflTransGen.refl
  | cons t ts ih =>
    intro x y
    have st := Step.mk (TileRule.mk t (hts t List.mem_cons_self)) x
      (ts.flatMap (fun t => [Sum.inl t.west, Sum.inr t.north]) ++ y)
    have rest := ih (fun s hs => hts s (List.mem_cons_of_mem _ hs))
      (x ++ [Sum.inr t.south, Sum.inl t.east]) y
    refine ReflTransGen.head ?_ (by simpa [List.append_assoc] using rest)
    simpa [List.append_assoc] using st

/-- In a tiling of the plane, the tiles of a triangle of size `n` lead from the staircase along its upper
left side to the path along its south side and its east side. -/
theorem derive_triangle {W : Set (Tile V H)} (n : ℕ) : ∀ f : ℤ → ℤ → Tile V H, (∀ i j, f i j ∈ W) →
    (∀ i j, (f i j).east = (f i (j + 1)).west) → (∀ i j, (f i j).south = (f (i + 1) j).north) →
    ∀ x y : List (V ⊕ H), ReflTransGen (Step (TileRule W))
      (x ++ (List.range n).flatMap (fun k : ℕ => [Sum.inl (f (-k) k).west, Sum.inr (f (-k) k).north]) ++ y)
      (x ++ (List.range n).map (fun k : ℕ => Sum.inr (f 0 k).south) ++
        (List.range n).map (fun k : ℕ => Sum.inl (f (-k) ((n : ℤ) - 1)).east) ++ y) := by
  induction n with
  | zero =>
    intro f _ _ _ x y
    simpa using ReflTransGen.refl
  | succ n ih =>
    intro f h1 h2 h3 x y
    have first := step_layer (W := W) ((List.range (n + 1)).map fun k : ℕ => f (-k) k)
      (fun t ht => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht
        exact h1 _ _) x y
    rw [List.flatMap_map, List.flatMap_map] at first
    refine first.trans ?_
    rw [peel (fun k : ℕ => (Sum.inr (f (-k) k).south : V ⊕ H))
      (fun k : ℕ => (Sum.inl (f (-k) k).east : V ⊕ H)) n]
    -- The inner colors of the layer form the staircase of size `n`, one column to the right.
    have mid : (List.range n).flatMap (fun k : ℕ => [(Sum.inl (f (-k) k).east : V ⊕ H),
          Sum.inr (f (-(k + 1 : ℕ)) (k + 1 : ℕ)).south]) =
        (List.range n).flatMap (fun k : ℕ => [Sum.inl (f (-k) (k + 1)).west, Sum.inr (f (-k) (k + 1)).north]) := by
      refine List.flatMap_congr fun k _ => ?_
      have a := h2 (-k) k
      have b := h3 (-(k + 1)) (k + 1)
      rw [show -((k : ℤ) + 1) + 1 = -k by ring] at b
      push_cast
      rw [a, b]
    rw [mid]
    have rest := ih (fun i j => f i (j + 1)) (fun i j => h1 _ _) (fun i j => h2 _ _) (fun i j => h3 _ _)
      (x ++ [Sum.inr (f 0 0).south]) ([Sum.inl (f (-n) n).east] ++ y)
    have south : (List.range (n + 1)).map (fun k : ℕ => (Sum.inr (f 0 k).south : V ⊕ H)) =
        Sum.inr (f 0 0).south :: (List.range n).map (fun k : ℕ => Sum.inr (f 0 (k + 1)).south) := by
      rw [List.range_succ_eq_map]
      simp [Function.comp_def]
    have east : (List.range (n + 1)).map (fun k : ℕ => (Sum.inl (f (-k) (((n + 1 : ℕ) : ℤ) - 1)).east : V ⊕ H)) =
        (List.range n).map (fun k : ℕ => Sum.inl (f (-k) (((n : ℤ) - 1) + 1)).east) ++
          [Sum.inl (f (-n) n).east] := by
      rw [List.range_succ]
      simp
    rw [south, east]
    simpa [List.append_assoc] using rest

/-- The automaton of the words whose letters are alternately in `V` and in `H`. The state `0` expects a
letter of `V`, the state `1` expects a letter of `H`, and the state `2` rejects. -/
def alternating (V H : Type*) : DFA (V ⊕ H) (Fin 3) where
  step s a := if s = 0 ∧ a.isLeft then 1 else if s = 1 ∧ a.isRight then 0 else 2
  start := 0
  accept := {0}

/-- A staircase is accepted. -/
theorem alternating_staircase (ts : List (Tile V H)) :
    (alternating V H).evalFrom 0 (ts.flatMap fun t => [Sum.inl t.west, Sum.inr t.north]) = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact ih

/-- The numbers of the two kinds of letters of a word that leads to the state `0`. -/
theorem alternating_count (w : List (V ⊕ H)) :
    ((alternating V H).evalFrom 0 w = 0 → w.countP Sum.isLeft = w.countP Sum.isRight) ∧
    ((alternating V H).evalFrom 1 w = 0 → w.countP Sum.isRight = w.countP Sum.isLeft + 1) ∧
    (alternating V H).evalFrom 2 w = 2 := by
  induction w with
  | nil => exact ⟨fun _ => rfl, fun h => absurd (show (1 : Fin 3) = 0 from h) (by decide), rfl⟩
  | cons a w ih =>
    have e : ∀ s, (alternating V H).evalFrom s (a :: w) =
        (alternating V H).evalFrom ((alternating V H).step s a) w := fun _ => rfl
    obtain ⟨h0, h1, h2⟩ := ih
    simp only [e]
    cases a with
    | inl v =>
      have s0 : (alternating V H).step 0 (.inl v) = 1 := rfl
      have s1 : (alternating V H).step 1 (.inl v) = 2 := rfl
      have s2 : (alternating V H).step 2 (.inl v) = 2 := rfl
      rw [s0, s1, s2, h2]
      refine ⟨fun h => ?_, fun h => absurd h (by decide), rfl⟩
      have := h1 h
      simp
      omega
    | inr x =>
      have s0 : (alternating V H).step 0 (.inr x) = 2 := rfl
      have s1 : (alternating V H).step 1 (.inr x) = 0 := rfl
      have s2 : (alternating V H).step 2 (.inr x) = 2 := rfl
      rw [s0, s1, s2, h2]
      refine ⟨fun h => absurd h (by decide), fun h => ?_, rfl⟩
      have := h0 h
      simp
      omega

/-- A step keeps the numbers of the two kinds of letters. -/
theorem countP_step {W : Set (Tile V H)} {u v : List (V ⊕ H)} (st : Step (TileRule W) u v) :
    v.countP Sum.isLeft = u.countP Sum.isLeft ∧ v.countP Sum.isRight = u.countP Sum.isRight := by
  obtain ⟨⟨t, _⟩, x, y⟩ := st
  simp [List.countP_append]

/-- The system of a tile set that tiles the plane does not preserve regular languages. -/
theorem not_preservesRegular_of_tiles {W : Set (Tile V H)} (h : Tiles W Set.univ) :
    ¬ PreservesRegular (TileRule W) := by
  intro hp
  obtain ⟨f, h1, h2, h3⟩ := h
  obtain ⟨σ, _, M, hM⟩ := hp (alternating V H).accepts ⟨Fin 3, inferInstance, alternating V H, rfl⟩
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

/-- If match-boundedness implies the preservation of regular languages, then the system of a finite tile
set preserves regular languages exactly if the set does not tile the plane. -/
theorem preservesRegular_iff {W : Set (Tile V H)} (hW : W.Finite)
    (known : MatchBounded (TileRule W) → PreservesRegular (TileRule W)) :
    PreservesRegular (TileRule W) ↔ ¬ Tiles W Set.univ :=
  ⟨fun hp hT => not_preservesRegular_of_tiles hT hp, fun hn => known ((matchBounded_iff hW).2 hn)⟩

/-- The words whose image under a renaming lies in a regular language form a regular language. -/
theorem isRegular_preimage_map {α β : Type*} (g : α → β) {K : Language β} (hK : K.IsRegular) :
    Language.IsRegular ({w | w.map g ∈ K} : Language α) := by
  obtain ⟨σ, hσ, M, rfl⟩ := hK
  exact ⟨σ, hσ, M.comap g, M.accepts_comap g⟩

/-- A derivation stays one under a renaming of the letters. -/
theorem reach_map {α β : Type*} {R : List α → List α → Prop} {S : List β → List β → Prop} (σ : α → β)
    (h : ∀ l r, R l r → S (l.map σ) (r.map σ)) {u v : List α} (d : ReflTransGen (Step R) u v) :
    ReflTransGen (Step S) (u.map σ) (v.map σ) := by
  refine ReflTransGen.lift (List.map σ) (fun _ _ st => ?_) d
  obtain ⟨rule, x, y⟩ := st
  simp only [List.map_append]
  exact Step.mk (h _ _ rule) _ _

/-- A bijective renaming of the letters carries the preservation of regular languages. -/
theorem PreservesRegular.of_equiv {α β : Type*} {R : List α → List α → Prop} {S : List β → List β → Prop}
    (e : α ≃ β) (h₁ : ∀ l r, R l r → S (l.map e) (r.map e))
    (h₂ : ∀ l r, S l r → R (l.map e.symm) (r.map e.symm)) (hS : PreservesRegular S) :
    PreservesRegular R := by
  intro L hL
  have h := isRegular_preimage_map e (hS _ (isRegular_preimage_map e.symm hL))
  have eq : ({v | ∃ w ∈ L, ReflTransGen (Step R) w v} : Language α) =
      {w | w.map e ∈ ({v | ∃ x ∈ ({x | x.map e.symm ∈ L} : Language β), ReflTransGen (Step S) x v} :
        Language β)} := by
    refine Set.ext fun v => ⟨?_, ?_⟩
    · rintro ⟨w, hw, d⟩
      refine ⟨w.map e, ?_, reach_map e h₁ d⟩
      show (w.map e).map e.symm ∈ L
      simpa [List.map_map] using hw
    · rintro ⟨x, hx, d⟩
      refine ⟨x.map e.symm, hx, ?_⟩
      simpa [List.map_map] using reach_map e.symm h₂ d
  rw [eq]
  exact h

/-- If the rules of a list of tiles preserve regular languages, then so does the system of the tiles. -/
theorem preservesRegular_tileSet (L : List (ℕ × ℕ × ℕ × ℕ)) (h : PreservesRegular (pairSystem (tileRules L))) :
    PreservesRegular (TileRule (tileSet L)) := by
  refine PreservesRegular.of_equiv Equiv.natSumNatEquivNat ?_ ?_ h
  · rintro _ _ ⟨t, ht⟩
    exact ⟨_, List.mem_map_of_mem ht, by simp, by simp⟩
  · rintro _ _ ⟨p, hp, rfl, rfl⟩
    obtain ⟨⟨w, n, s, e⟩, ht, rfl⟩ := List.mem_map.1 hp
    have a1 : ∀ k : ℕ, Equiv.natSumNatEquivNat.symm (2 * k) = .inl k := fun k => by
      rw [Equiv.symm_apply_eq]; simp
    have a2 : ∀ k : ℕ, Equiv.natSumNatEquivNat.symm (2 * k + 1) = .inr k := fun k => by
      rw [Equiv.symm_apply_eq]; simp
    simp only [List.map_cons, List.map_nil, a1, a2]
    exact TileRule.mk (W := tileSet L) ⟨w, n, s, e⟩ ht

/-- The preservation of regular languages is undecidable, by the theorem of Berger, if each match-bounded
system preserves regular languages. -/
theorem not_computable_preservesRegular (berger : ¬ ComputablePred TilesPlane)
    (known : ∀ R : List ((ℕ × ℕ) × (ℕ × ℕ)), MatchBounded (pairSystem R) → PreservesRegular (pairSystem R)) :
    ¬ ComputablePred fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) => PreservesRegular (pairSystem R) := by
  intro h
  have reduction : ∀ L, ¬ TilesPlane L ↔ PreservesRegular (pairSystem (tileRules L)) := fun L =>
    ⟨fun hn => known _ ((matchBounded_tileRules L).2 hn),
      fun hp hT => not_preservesRegular_of_tiles hT (preservesRegular_tileSet L hp)⟩
  have h1 : ComputablePred fun L => ¬ TilesPlane L :=
    ComputablePred.computable_of_manyOneReducible ⟨tileRules, primrec_tileRules.to_comp, reduction⟩ h
  have h2 := h1.not
  simp only [not_not] at h2
  exact berger h2

end ObservationBoundary.Meta.MatchBounds
