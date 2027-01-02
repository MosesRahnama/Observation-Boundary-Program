/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatchBounds.LetterLevels

set_option autoImplicit false

/-!
# Rules with three letters

Each Wang tile `t` with the colors `w`, `n`, `s`, `e` gives the two rules `w n → [t]` and `[t] → s e` with a
new letter `[t]`. Two steps with these rules have the effect of one step of the rule `w n → s e`. So the
least match bound of the new system is twice the least match bound of the system of the tiles, and
match-boundedness is undecidable for systems in which each rule has one of the forms `a b → c` and
`a → b c`.
-/

namespace ObservationBoundary.Meta.MatchBounds

open Relation

variable {V H : Type*}

/-- The colors of the sides and one letter for each tile. -/
abbrev SplitLetter (V H : Type*) := (V ⊕ H) ⊕ Tile V H

/-- The rules `w n → [t]` and `[t] → s e` of each tile. -/
inductive SplitRule (W : Set (Tile V H)) : List (SplitLetter V H) → List (SplitLetter V H) → Prop
  | join (t : Tile V H) (ht : t ∈ W) :
      SplitRule W [.inl (.inl t.west), .inl (.inr t.north)] [.inr t]
  | split (t : Tile V H) (ht : t ∈ W) :
      SplitRule W [.inr t] [.inl (.inr t.south), .inl (.inl t.east)]

/-- The word `y` with heights covers the word `x`: each color of height `h` has a height `k` with
`h ≤ 2 k`, and each letter `[t]` stands for the two letters after the step with the tile `t`. -/
inductive Covers (W : Set (Tile V H)) : HWord (SplitLetter V H) → HWord (V ⊕ H) → Prop
  | nil : Covers W [] []
  | color {x : HWord (SplitLetter V H)} {y : HWord (V ⊕ H)} (a : V ⊕ H) (h k : ℕ) (hk : h ≤ 2 * k)
      (rest : Covers W x y) : Covers W ((.inl a, h) :: x) ((a, k) :: y)
  | tile {x : HWord (SplitLetter V H)} {y : HWord (V ⊕ H)} (t : Tile V H) (h k k' : ℕ) (h1 : h ≤ 2 * k)
      (h2 : t ∈ W → h + 1 ≤ 2 * k ∧ h + 1 ≤ 2 * k') (rest : Covers W x y) :
      Covers W ((.inr t, h) :: x) ((.inr t.south, k) :: (.inl t.east, k') :: y)

theorem Covers.append {W : Set (Tile V H)} {x x' : HWord (SplitLetter V H)} {y y' : HWord (V ⊕ H)}
    (h : Covers W x y) (h' : Covers W x' y') : Covers W (x ++ x') (y ++ y') := by
  induction h with
  | nil => exact h'
  | color a h k hk _ ih => exact Covers.color a h k hk ih
  | tile t h k k' h1 h2 _ ih => exact Covers.tile t h k k' h1 h2 ih

theorem Covers.split {W : Set (Tile V H)} (x : HWord (SplitLetter V H)) :
    ∀ {x' : HWord (SplitLetter V H)} {y : HWord (V ⊕ H)}, Covers W (x ++ x') y →
      ∃ y1 y2, y = y1 ++ y2 ∧ Covers W x y1 ∧ Covers W x' y2 := by
  induction x with
  | nil => intro x' y h; exact ⟨[], y, rfl, Covers.nil, h⟩
  | cons z x ih =>
    intro x' y h
    rw [List.cons_append] at h
    cases h with
    | color a h k hk rest =>
      obtain ⟨y1, y2, rfl, c1, c2⟩ := ih rest
      exact ⟨(a, k) :: y1, y2, rfl, Covers.color a h k hk c1, c2⟩
    | tile t h k k' h1 h2 rest =>
      obtain ⟨y1, y2, rfl, c1, c2⟩ := ih rest
      exact ⟨(.inr t.south, k) :: (.inl t.east, k') :: y1, y2, rfl, Covers.tile t h k k' h1 h2 c1, c2⟩

theorem Covers.bound {W : Set (Tile V H)} {x : HWord (SplitLetter V H)} {y : HWord (V ⊕ H)} {c : ℕ}
    (h : Covers W x y) (hy : ∀ z ∈ y, z.2 ≤ c) : ∀ z ∈ x, z.2 ≤ 2 * c := by
  induction h with
  | nil => intro z hz; simp at hz
  | color a h k hk _ ih =>
    intro z hz
    have hk' := hy (a, k) List.mem_cons_self
    rcases List.mem_cons.1 hz with rfl | hz
    · simp only at hk' ⊢
      omega
    · exact ih (fun z hz => hy z (List.mem_cons_of_mem _ hz)) z hz
  | tile t h k k' h1 h2 _ ih =>
    intro z hz
    have hk' := hy (.inr t.south, k) List.mem_cons_self
    rcases List.mem_cons.1 hz with rfl | hz
    · simp only at hk' ⊢
      omega
    · exact ih (fun z hz => hy z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) z hz

/-- Each word is covered by a word that the system of the tiles reaches from heights zero. -/
theorem exists_covers_start (W : Set (Tile V H)) (z : List (SplitLetter V H)) :
    ∃ w y, ReflTransGen (MStep (TileRule W)) (start w) y ∧ Covers W (start z) y := by
  induction z with
  | nil => exact ⟨[], [], ReflTransGen.refl, Covers.nil⟩
  | cons a z ih =>
    obtain ⟨w, y, hy, hc⟩ := ih
    obtain a | t := a
    · refine ⟨a :: w, (a, 0) :: y, ?_, Covers.color a 0 0 (by omega) hc⟩
      have := reach_context hy [(a, 0)] []
      simpa [start] using this
    · by_cases ht : t ∈ W
      · refine ⟨.inl t.west :: .inr t.north :: w, (.inr t.south, 1) :: (.inl t.east, 1) :: y, ?_,
          Covers.tile t 0 1 1 (by omega) (fun _ => by omega) hc⟩
        have a1 := MStep.mk (TileRule.mk t ht) [] [(Sum.inl t.west, 0), (Sum.inr t.north, 0)] (start w) rfl 0
          (by simp) (by simp)
        have a2 := reach_context hy [(Sum.inr t.south, 1), (Sum.inl t.east, 1)] []
        refine ReflTransGen.head ?_ (by simpa using a2)
        simpa [start] using a1
      · refine ⟨.inr t.south :: .inl t.east :: w, (.inr t.south, 0) :: (.inl t.east, 0) :: y, ?_,
          Covers.tile t 0 0 0 (by omega) (fun h => absurd h ht) hc⟩
        have := reach_context hy [(Sum.inr t.south, 0), (Sum.inl t.east, 0)] []
        simpa [start] using this

/-- A step with the short rules needs at most one step of the system of the tiles. -/
theorem Covers.step {W : Set (Tile V H)} {x x' : HWord (SplitLetter V H)} {y : HWord (V ⊕ H)}
    (h : Covers W x y) (st : MStep (SplitRule W) x x') :
    ∃ y', ReflTransGen (MStep (TileRule W)) y y' ∧ Covers W x' y' := by
  obtain ⟨rule, p, u, q, letters, m, mem, least⟩ := st
  obtain ⟨y1, y2, rfl, c1, c2⟩ := Covers.split (p ++ u) h
  obtain ⟨y0, y1, rfl, c0, c1⟩ := Covers.split p c1
  cases rule with
  | join t ht =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, u = [(.inl (.inl t.west), a), (.inl (.inr t.north), b)] := by
      match u, letters with
      | [(c1, a), (c2, b)], h =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
        exact ⟨a, b, by rw [h.1, h.2]⟩
    have ha : m ≤ a := least a (by simp)
    have hb : m ≤ b := least b (by simp)
    cases c1 with
    | color _ _ k hk rest =>
      cases rest with
      | color _ _ k' hk' rest =>
        cases rest
        refine ⟨y0 ++ [(.inr t.south, min k k' + 1), (.inl t.east, min k k' + 1)] ++ y2, ?_, ?_⟩
        · refine ReflTransGen.single ?_
          have := MStep.mk (TileRule.mk t ht) y0 [(Sum.inl t.west, k), (Sum.inr t.north, k')] y2 rfl (min k k')
            (by rcases Nat.le_total k k' with h | h <;> simp [h]) (by simp)
          simpa using this
        · refine (c0.append ?_).append c2
          refine Covers.tile t _ _ _ ?_ (fun _ => ⟨?_, ?_⟩) Covers.nil <;>
            · rcases Nat.le_total k k' with h | h <;> simp only [h, min_eq_left, min_eq_right] <;> omega
  | split t ht =>
    obtain ⟨a, rfl⟩ : ∃ a, u = [(.inr t, a)] := by
      match u, letters with
      | [(c1, a)], h =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
        exact ⟨a, by rw [h]⟩
    have ha : m = a := by simpa using mem
    subst ha
    cases c1 with
    | tile _ _ k k' h1 h2 rest =>
      cases rest
      obtain ⟨b1, b2⟩ := h2 ht
      refine ⟨_, ReflTransGen.refl, (c0.append ?_).append c2⟩
      exact Covers.color _ _ _ b1 (Covers.color _ _ _ b2 Covers.nil)

/-- A match bound `c` of the system of the tiles gives the match bound `2 c` of the short rules. -/
theorem matchBoundedBy_splitRule {W : Set (Tile V H)} {c : ℕ} (h : MatchBoundedBy (TileRule W) c) :
    MatchBoundedBy (SplitRule W) (2 * c) := by
  intro z v hv
  obtain ⟨w, y0, hy0, hc0⟩ := exists_covers_start W z
  obtain ⟨y, hy, hc⟩ : ∃ y, ReflTransGen (MStep (TileRule W)) (start w) y ∧ Covers W v y := by
    induction hv with
    | refl => exact ⟨y0, hy0, hc0⟩
    | tail _ st ih =>
      obtain ⟨y, hy, hc⟩ := ih
      obtain ⟨y', hy', hc'⟩ := hc.step st
      exact ⟨y', hy.trans hy', hc'⟩
  exact hc.bound (h w y hy)

/-- One step of the system of the tiles gives two steps of the short rules with doubled heights. -/
theorem double_step {W : Set (Tile V H)} {u v : HWord (V ⊕ H)} (st : MStep (TileRule W) u v) :
    ReflTransGen (MStep (SplitRule W)) (u.map fun z => ((Sum.inl z.1 : SplitLetter V H), 2 * z.2))
      (v.map fun z => ((Sum.inl z.1 : SplitLetter V H), 2 * z.2)) := by
  obtain ⟨⟨t, ht⟩, x, u, y, letters, m, mem, least⟩ := st
  obtain ⟨a, b, rfl⟩ : ∃ a b, u = [(.inl t.west, a), (.inr t.north, b)] := by
    match u, letters with
    | [(c1, a), (c2, b)], h =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      exact ⟨a, b, by rw [h.1, h.2]⟩
  have ha : m ≤ a := least a (by simp)
  have hb : m ≤ b := least b (by simp)
  have hm : 2 * m = 2 * a ∨ 2 * m = 2 * b := by
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
    omega
  have s1 := MStep.mk (SplitRule.join t ht) (x.map fun z => ((Sum.inl z.1 : SplitLetter V H), 2 * z.2))
    [(.inl (.inl t.west), 2 * a), (.inl (.inr t.north), 2 * b)]
    (y.map fun z => ((Sum.inl z.1 : SplitLetter V H), 2 * z.2)) rfl (2 * m) (by simpa using hm)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro n (rfl | rfl) <;> omega)
  have s2 := MStep.mk (SplitRule.split t ht) (x.map fun z => ((Sum.inl z.1 : SplitLetter V H), 2 * z.2))
    [(.inr t, 2 * m + 1)] (y.map fun z => ((Sum.inl z.1 : SplitLetter V H), 2 * z.2)) rfl (2 * m + 1) (by simp)
    (by simp)
  refine (ReflTransGen.single ?_).tail ?_ (b := x.map (fun z => ((Sum.inl z.1 : SplitLetter V H), 2 * z.2)) ++
    [((.inr t : SplitLetter V H), 2 * m + 1)] ++ y.map fun z => ((Sum.inl z.1 : SplitLetter V H), 2 * z.2))
  · simpa using s1
  · have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    simpa [e] using s2

/-- A match bound `2 c + 1` of the short rules gives the match bound `c` of the system of the tiles. -/
theorem matchBoundedBy_of_splitRule {W : Set (Tile V H)} {c : ℕ}
    (h : MatchBoundedBy (SplitRule W) (2 * c + 1)) : MatchBoundedBy (TileRule W) c := by
  intro w v hv z hz
  have key : ReflTransGen (MStep (SplitRule W)) (start (w.map Sum.inl))
      (v.map fun z => ((Sum.inl z.1 : SplitLetter V H), 2 * z.2)) := by
    have e : start (w.map Sum.inl) = (start w).map fun z => ((Sum.inl z.1 : SplitLetter V H), 2 * z.2) := by
      simp [start, List.map_map, Function.comp_def]
    rw [e]
    clear hz
    induction hv with
    | refl => exact ReflTransGen.refl
    | tail _ st ih => exact ih.trans (double_step st)
  have := h _ _ key _ (List.mem_map_of_mem hz)
  simp only at this
  omega

/-- The short rules are match-bounded exactly if the system of the tiles is match-bounded. -/
theorem matchBounded_splitRule_iff (W : Set (Tile V H)) :
    MatchBounded (SplitRule W) ↔ MatchBounded (TileRule W) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, matchBoundedBy_of_splitRule fun w v hv z hz => (hc w v hv z hz).trans (by omega)⟩
  · rintro ⟨c, hc⟩
    exact ⟨2 * c, matchBoundedBy_splitRule hc⟩

section Undecidability

/-- A finite system over the letters `0, 1, 2, …` in which each rule has three letters. The entry
`(true, a, b, c)` is the rule `a b → c`, and `(false, a, b, c)` is the rule `a → b c`. -/
def tripleSystem (R : List (Bool × ℕ × ℕ × ℕ)) : List ℕ → List ℕ → Prop := fun l r =>
  ∃ a b c, ((true, a, b, c) ∈ R ∧ l = [a, b] ∧ r = [c]) ∨ ((false, a, b, c) ∈ R ∧ l = [a] ∧ r = [b, c])

/-- The number of the letter `[t]`. -/
def tileCode (t : ℕ × ℕ × ℕ × ℕ) : ℕ := 3 * Nat.pair t.1 (Nat.pair t.2.1 (Nat.pair t.2.2.1 t.2.2.2)) + 2

/-- The short rules of a list of tiles. -/
def tripleRules (L : List (ℕ × ℕ × ℕ × ℕ)) : List (Bool × ℕ × ℕ × ℕ) :=
  L.map (fun t => (true, 3 * t.1, 3 * t.2.1 + 1, tileCode t)) ++
    L.map fun t => (false, tileCode t, 3 * t.2.2.1 + 1, 3 * t.2.2.2)

/-- The numbers of the letters. -/
def letterCode : SplitLetter ℕ ℕ → ℕ
  | .inl (.inl v) => 3 * v
  | .inl (.inr h) => 3 * h + 1
  | .inr t => tileCode (t.west, t.north, t.south, t.east)

/-- The letter with a given number. -/
def letterDecode (n : ℕ) : SplitLetter ℕ ℕ :=
  if n % 3 = 0 then .inl (.inl (n / 3))
  else if n % 3 = 1 then .inl (.inr (n / 3))
  else .inr ⟨(n / 3).unpair.1, (n / 3).unpair.2.unpair.1, (n / 3).unpair.2.unpair.2.unpair.1,
    (n / 3).unpair.2.unpair.2.unpair.2⟩

theorem letterDecode_code (a : SplitLetter ℕ ℕ) : letterDecode (letterCode a) = a := by
  obtain (v | h) | t := a
  · have e1 : 3 * v % 3 = 0 := by omega
    have e2 : 3 * v / 3 = v := by omega
    simp [letterCode, letterDecode, e1, e2]
  · have e1 : (3 * h + 1) % 3 = 1 := by omega
    have e2 : (3 * h + 1) / 3 = h := by omega
    simp [letterCode, letterDecode, e1, e2]
  · have e1 : ∀ m, (3 * m + 2) % 3 = 2 := fun m => by omega
    have e2 : ∀ m, (3 * m + 2) / 3 = m := fun m => by omega
    simp [letterCode, letterDecode, tileCode, e1, e2]

theorem matchBoundedBy_tripleRules (L : List (ℕ × ℕ × ℕ × ℕ)) (c : ℕ) :
    MatchBoundedBy (tripleSystem (tripleRules L)) c ↔ MatchBoundedBy (SplitRule (tileSet L)) c := by
  constructor
  · refine MatchBoundedBy.of_map letterCode ?_
    rintro _ _ (⟨t, ht⟩ | ⟨t, ht⟩)
    · refine ⟨_, _, _, Or.inl ⟨List.mem_append_left _ (List.mem_map_of_mem ht), ?_, ?_⟩⟩ <;> simp [letterCode]
    · refine ⟨_, _, _, Or.inr ⟨List.mem_append_right _ (List.mem_map_of_mem ht), ?_, ?_⟩⟩ <;> simp [letterCode]
  · refine MatchBoundedBy.of_map letterDecode ?_
    rintro _ _ ⟨a, b, d, ⟨hm, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩⟩
    · obtain ⟨t, ht, e⟩ : ∃ t ∈ L, (true, 3 * t.1, 3 * t.2.1 + 1, tileCode t) = (true, a, b, d) := by
        rcases List.mem_append.1 hm with h | h
        · exact List.mem_map.1 h
        · obtain ⟨t, -, e⟩ := List.mem_map.1 h
          simp at e
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨w, n, s, e⟩ := t
      have a1 := letterDecode_code (.inl (.inl w))
      have a2 := letterDecode_code (.inl (.inr n))
      have a3 := letterDecode_code (.inr ⟨w, n, s, e⟩)
      simp only [letterCode] at a1 a2 a3
      simp only [List.map_cons, List.map_nil, a1, a2, a3]
      exact SplitRule.join (W := tileSet L) ⟨w, n, s, e⟩ ht
    · obtain ⟨t, ht, e⟩ : ∃ t ∈ L, (false, tileCode t, 3 * t.2.2.1 + 1, 3 * t.2.2.2) = (false, a, b, d) := by
        rcases List.mem_append.1 hm with h | h
        · obtain ⟨t, -, e⟩ := List.mem_map.1 h
          simp at e
        · exact List.mem_map.1 h
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨w, n, s, e⟩ := t
      have a1 := letterDecode_code (.inl (.inl e))
      have a2 := letterDecode_code (.inl (.inr s))
      have a3 := letterDecode_code (.inr ⟨w, n, s, e⟩)
      simp only [letterCode] at a1 a2 a3
      simp only [List.map_cons, List.map_nil, a1, a2, a3]
      exact SplitRule.split (W := tileSet L) ⟨w, n, s, e⟩ ht

/-- The short rules of a list of tiles are match-bounded exactly if the tiles do not tile the plane. -/
theorem matchBounded_tripleRules (L : List (ℕ × ℕ × ℕ × ℕ)) :
    MatchBounded (tripleSystem (tripleRules L)) ↔ ¬ TilesPlane L := by
  rw [TilesPlane, ← matchBounded_iff (tileSet_finite L), ← matchBounded_splitRule_iff]
  exact exists_congr fun c => matchBoundedBy_tripleRules L c

theorem primrec_tripleRules : Primrec tripleRules := by
  have t : Primrec fun p : List (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) => p.2 := Primrec.snd
  have w := Primrec.fst.comp t
  have n := Primrec.fst.comp (Primrec.snd.comp t)
  have s := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp t))
  have e := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp t))
  have three : ∀ {f : List (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) → ℕ} (k : ℕ), Primrec f →
      Primrec fun p => 3 * f p + k := fun k hf =>
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) hf) (Primrec.const k)
  have code : Primrec fun p : List (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) => tileCode p.2 :=
    three 2 (Primrec₂.natPair.comp w (Primrec₂.natPair.comp n (Primrec₂.natPair.comp s e)))
  have mul : ∀ {f : List (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) → ℕ}, Primrec f → Primrec fun p => 3 * f p :=
    fun hf => Primrec.nat_mul.comp (Primrec.const 3) hf
  refine Primrec.list_append.comp (Primrec.list_map Primrec.id ?_) (Primrec.list_map Primrec.id ?_)
  · exact (Primrec.const true).pair ((mul w).pair ((three 1 n).pair code))
  · exact (Primrec.const false).pair (code.pair ((three 1 s).pair (mul e)))

/-- Match-boundedness is undecidable for systems in which each rule has one of the forms `a b → c` and
`a → b c`, by the theorem of Berger on the domino problem. -/
theorem not_computable_matchBounded_three (berger : ¬ ComputablePred TilesPlane) :
    ¬ ComputablePred fun R : List (Bool × ℕ × ℕ × ℕ) => MatchBounded (tripleSystem R) := by
  intro h
  have h1 : ComputablePred fun L => MatchBounded (tripleSystem (tripleRules L)) :=
    ComputablePred.computable_of_manyOneReducible ⟨tripleRules, primrec_tripleRules.to_comp, fun _ => Iff.rfl⟩ h
  have h2 : ComputablePred fun L => ¬ TilesPlane L := by
    have e : (fun L => MatchBounded (tripleSystem (tripleRules L))) = fun L => ¬ TilesPlane L :=
      funext fun L => propext (matchBounded_tripleRules L)
    rwa [e] at h1
  have h3 := h2.not
  simp only [not_not] at h3
  exact berger h3

end Undecidability

end ObservationBoundary.Meta.MatchBounds
