/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatchBounds.Lengths
import ObservationBoundary.Meta.MatchBounds.SplitRules
import ObservationBoundary.Meta.MatchBounds.TwoLetters
import ObservationBoundary.Meta.MatchBounds.TopHeights
import ObservationBoundary.Meta.MatchBounds.CyclicWords
import ObservationBoundary.Meta.MatchBounds.InverseSystems

set_option autoImplicit false

/-!
# Consequences of the undecidability of match-boundedness

The coded tile systems terminate, so match-boundedness is undecidable on terminating systems. The finite
match-bounded systems form a complete enumerable set, and no computable function of the number of rules bounds
the least match bound. In contrast, top-boundedness of the system of a finite tile set is a property of a
finite graph. For a finite tile set, match-boundedness, change-boundedness, both properties of the inverse
system, linear lengths of derivations and the preservation of regular languages are all equivalent to the
absence of a tiling of the plane.
-/

namespace ObservationBoundary.Meta.MatchBounds
open Relation

/-! ### Termination -/

/-- A system terminates if each step decreases a natural number. -/
theorem terminates_of_measure {α : Type*} {R : List α → List α → Prop} (m : List α → ℕ)
    (h : ∀ u v, Step R u v → m v < m u) : Terminates R := by
  rintro ⟨f, hf⟩
  have key : ∀ n, m (f n) + n ≤ m (f 0) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have := h _ _ (hf n)
      omega
  have := key (m (f 0) + 1)
  omega

/-- The number of pairs of a letter `true` and a later letter `false`. -/
def inversions : List Bool → ℕ
  | [] => 0
  | true :: w => w.count false + inversions w
  | false :: w => inversions w

theorem inversions_append (x y : List Bool) :
    inversions (x ++ y) = inversions x + inversions y + x.count true * y.count false := by
  induction x with
  | nil => simp [inversions]
  | cons b x ih =>
    cases b
    · simp [inversions, ih]
    · simp only [List.cons_append, inversions, ih, List.count_append, List.count_cons_self]
      ring

/-- The exchange of a neighboring pair `true false` removes one pair. -/
theorem inversions_exchange (x y : List Bool) :
    inversions (x ++ [true, false] ++ y) = inversions (x ++ [false, true] ++ y) + 1 := by
  simp only [inversions_append, List.count_append]
  simp [inversions]
  ring

/-- The sides for which a letter of the rules with three letters stands: `true` is a vertical side and
`false` is a horizontal side. A tile letter stands for its south side and its east side. -/
def letterSides (n : ℕ) : List Bool :=
  if n % 3 = 0 then [true] else if n % 3 = 1 then [false] else [false, true]

/-- The rules with three letters of a list of tiles terminate. -/
theorem terminates_tripleRules (L : List (ℕ × ℕ × ℕ × ℕ)) : Terminates (tripleSystem (tripleRules L)) := by
  have s0 : ∀ n, n % 3 = 0 → letterSides n = [true] := fun n h => by simp [letterSides, h]
  have s1 : ∀ n, n % 3 = 1 → letterSides n = [false] := fun n h => by simp [letterSides, h]
  have s2 : ∀ n, n % 3 = 2 → letterSides n = [false, true] := fun n h => by simp [letterSides, h]
  have code : ∀ t, tileCode t % 3 = 2 := fun t => by
    rw [tileCode]
    omega
  refine terminates_of_measure
    (fun w => 2 * inversions (w.flatMap letterSides) + w.countP fun n => n % 3 = 2) ?_
  rintro _ _ ⟨⟨a, b, c, ⟨hm, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩⟩, x, y⟩
  · obtain ⟨ha, hb, hc⟩ : a % 3 = 0 ∧ b % 3 = 1 ∧ c % 3 = 2 := by
      rcases List.mem_append.1 hm with h | h
      · obtain ⟨t, -, e⟩ := List.mem_map.1 h
        simp only [Prod.mk.injEq, true_and] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨by omega, by omega, code t⟩
      · obtain ⟨t, -, e⟩ := List.mem_map.1 h
        simp at e
    have e1 : (x ++ [a, b] ++ y).flatMap letterSides =
        x.flatMap letterSides ++ [true, false] ++ y.flatMap letterSides := by
      simp [s0 a ha, s1 b hb]
    have e2 : (x ++ [c] ++ y).flatMap letterSides =
        x.flatMap letterSides ++ [false, true] ++ y.flatMap letterSides := by
      simp [s2 c hc]
    have key := inversions_exchange (x.flatMap letterSides) (y.flatMap letterSides)
    simp only [e1, e2, key, List.countP_append, List.countP_cons, List.countP_nil, ha, hb, hc]
    simp
    omega
  · obtain ⟨ha, hb, hc⟩ : a % 3 = 2 ∧ b % 3 = 1 ∧ c % 3 = 0 := by
      rcases List.mem_append.1 hm with h | h
      · obtain ⟨t, -, e⟩ := List.mem_map.1 h
        simp at e
      · obtain ⟨t, -, e⟩ := List.mem_map.1 h
        simp only [Prod.mk.injEq, true_and] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨code t, by omega, by omega⟩
    have e : (x ++ [b, c] ++ y).flatMap letterSides = (x ++ [a] ++ y).flatMap letterSides := by
      simp [s2 a ha, s1 b hb, s0 c hc]
    simp only [e, List.countP_append, List.countP_cons, List.countP_nil, ha, hb, hc]
    simp

/-- A step of a system is a step of each larger system. -/
theorem Step.mono {α : Type*} {R S : List α → List α → Prop} (h : ∀ l r, R l r → S l r) {u v : List α}
    (st : Step R u v) : Step S u v := by
  obtain ⟨rule, x, y⟩ := st
  exact Step.mk (h _ _ rule) x y

/-- Each step on words is a step with match heights for all heights of the letters. -/
theorem Step.exists_mstep {α : Type*} {R : List α → List α → Prop} (hR : ∀ l r, R l r → l ≠ [])
    {u : HWord α} {w : List α} (st : Step R (u.map Prod.fst) w) :
    ∃ v, MStep R u v ∧ v.map Prod.fst = w := by
  generalize e : u.map Prod.fst = z at st
  obtain ⟨rule, x, y⟩ := st
  rename_i l r
  obtain ⟨xu, y', rfl, hxu, rfl⟩ := List.map_eq_append_iff.1 e
  obtain ⟨x', u', rfl, rfl, hu⟩ := List.map_eq_append_iff.1 hxu
  have ne : u'.map Prod.snd ≠ [] := by
    intro h
    rw [List.map_eq_nil_iff] at h
    subst h
    exact hR _ _ rule hu.symm
  obtain ⟨m, mem, least⟩ := exists_least _ ne
  refine ⟨_, MStep.mk rule x' u' y' hu m mem least, ?_⟩
  simp [Function.comp_def]

theorem MStep.word_step {α : Type*} {R : List α → List α → Prop} {u v : HWord α} (st : MStep R u v) :
    Step R (u.map Prod.fst) (v.map Prod.fst) := by
  obtain ⟨rule, x, u, y, letters, m, -, -⟩ := st
  subst letters
  have := Step.mk rule (x.map Prod.fst) (y.map Prod.fst)
  simpa [Function.comp_def] using this

/-- The coded rules terminate if each step of the system decreases a natural number. -/
theorem terminates_codeRule {n : ℕ} {R : List (Fin n) → List (Fin n) → Prop}
    (hR : ∀ l r, R l r → l.length = r.length ∧ l ≠ []) (m : List (Fin n) → ℕ)
    (h : ∀ u v, Step R u v → m v < m u) : Terminates (CodeRule R) := by
  have code_ne : ∀ l r, CodeRule R l r → l ≠ [] := by
    rintro _ _ ⟨rule⟩ e
    rename_i l r
    obtain ⟨k, l', rfl⟩ := List.exists_cons_of_ne_nil (hR _ _ rule).2
    exact codeWord_ne_nil n k (List.append_eq_nil_iff.1 e).1
  have key : ∀ (N : ℕ) (P : List (Piece n)), Aligned P → m ((decoded P).map Prod.fst) = N →
      ∀ f : ℕ → List Bool, f 0 = (piecesWord P).map Prod.fst →
        ¬ ∀ k, Step (CodeRule R) (f k) (f (k + 1)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro P al hN f h0 hf
      have st := hf 0
      rw [h0] at st
      obtain ⟨v, st, hv⟩ := st.exists_mstep code_ne
      obtain ⟨P', rfl, al', st'⟩ := al.step hR st
      have less := h _ _ st'.word_step
      exact ih _ (hN ▸ less) P' al' rfl (fun k => f (k + 1)) hv.symm fun k => hf (k + 1)
  rintro ⟨f, hf⟩
  obtain ⟨P, hP, al, -⟩ := exists_aligned_start n (f 0)
  refine key _ P al rfl f ?_ hf
  rw [hP]
  simp [start, Function.comp_def]

/-- The coded rules of a list of tiles terminate. -/
theorem terminates_codedTileRules (L : List (ℕ × ℕ × ℕ × ℕ)) :
    Terminates fun l r : List Bool => (l, r) ∈ codedTileRules L := by
  obtain ⟨-, below⟩ := tileBound_spec L
  -- the system of the tiles with the letters below the bound
  let R : List (Fin (tileBound L)) → List (Fin (tileBound L)) → Prop :=
    fun l r => pairSystem (tileRules L) (l.map Fin.val) (r.map Fin.val)
  have hR : ∀ l r, R l r → l.length = r.length ∧ l ≠ [] := by
    rintro l r ⟨p, -, hl, hr⟩
    have a := congrArg List.length hl
    have b := congrArg List.length hr
    simp only [List.length_map, List.length_cons, List.length_nil] at a b
    refine ⟨a.trans b.symm, ?_⟩
    rintro rfl
    simp at a
  have coded : ∀ u v, (u, v) ∈ codedTileRules L → CodeRule R u v := by
    intro u v h
    obtain ⟨p, hp, e⟩ := List.mem_map.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨h1, h2, h3, h4⟩ := below p hp
    have rule : R [⟨p.1.1, h1⟩, ⟨p.1.2, h2⟩] [⟨p.2.1, h3⟩, ⟨p.2.2, h4⟩] := ⟨p, hp, rfl, rfl⟩
    simpa [codeOf] using CodeRule.mk rule
  have stop : Terminates (CodeRule R) := by
    refine terminates_codeRule hR (fun w => inversions ((w.map Fin.val).map fun a => a % 2 = 0)) ?_
    rintro _ _ ⟨⟨p, hp, hl, hr⟩, x, y⟩
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
    simp only [List.map_append, hl, hr]
    have key := inversions_exchange ((x.map Fin.val).map fun a => decide (a % 2 = 0))
      ((y.map Fin.val).map fun a => decide (a % 2 = 0))
    have a1 : ∀ k : ℕ, decide ((2 * k) % 2 = 0) = true := fun k => by simp
    have a2 : ∀ k : ℕ, decide ((2 * k + 1) % 2 = 0) = false := fun k => by simp
    simp only [List.map_cons, List.map_nil, a1, a2]
    omega
  rintro ⟨f, hf⟩
  exact stop ⟨f, fun k => (hf k).mono coded⟩

/-! ### Undecidability on terminating systems -/

/-- On the class of all inputs the definition agrees with the usual one. -/
theorem undecidableOn_univ_iff {γ : Type*} [Primcodable γ] {P : γ → Prop} :
    UndecidableOn (fun _ => True) P ↔ ¬ ComputablePred P := by
  constructor
  · rintro h ⟨_, hP⟩
    exact h ⟨fun a => Part.some (decide (P a)), hP.partrec, fun a _ =>
      ⟨_, Part.mem_some _, decide_eq_true_iff⟩⟩
  · rintro h ⟨f, hf, hP⟩
    exact h (computablePred_of_partrec hf fun a => hP a trivial)

/-- A computable map from lists of tiles into a class transfers the undecidability of the domino problem to
the class. -/
theorem undecidableOn_of_tiles {γ : Type*} [Primcodable γ] {K P : γ → Prop}
    (berger : ¬ ComputablePred TilesPlane) {f : List (ℕ × ℕ × ℕ × ℕ) → γ} (hf : Computable f)
    (hK : ∀ L, K (f L)) (hP : ∀ L, P (f L) ↔ ¬ TilesPlane L) : UndecidableOn K P := by
  rintro ⟨g, hg, same⟩
  have h1 : ComputablePred fun L => ¬ TilesPlane L :=
    computablePred_of_partrec (hg.comp hf) fun L => by
      obtain ⟨b, hb, e⟩ := same _ (hK L)
      exact ⟨b, hb, e.trans (hP L)⟩
  have h2 := h1.not
  simp only [not_not] at h2
  exact berger h2

/-- No algorithm decides match-boundedness for the terminating systems in which each rule has one of the
forms `a b → c` and `a → b c`. -/
theorem matchBounded_undecidableOn_three (berger : ¬ ComputablePred TilesPlane) :
    UndecidableOn (fun R : List (Bool × ℕ × ℕ × ℕ) => Terminates (tripleSystem R))
      (fun R => MatchBounded (tripleSystem R)) :=
  undecidableOn_of_tiles berger primrec_tripleRules.to_comp terminates_tripleRules matchBounded_tripleRules

/-- No algorithm decides match-boundedness for the terminating length-preserving systems over two letters. -/
theorem matchBounded_undecidableOn_bool (berger : ¬ ComputablePred TilesPlane) :
    UndecidableOn (fun R : List (List Bool × List Bool) =>
        (∀ p ∈ R, p.1.length = p.2.length) ∧ Terminates fun l r => (l, r) ∈ R)
      (fun R => MatchBounded fun l r => (l, r) ∈ R) := by
  refine undecidableOn_of_tiles berger primrec_codedTileRules.to_comp
    (fun L => ⟨?_, terminates_codedTileRules L⟩) matchBounded_codedTileRules
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨h1, h2, h3, h4⟩ := (tileBound_spec L).2 q hq
  simp only [List.length_append, length_codeWord h1, length_codeWord h2, length_codeWord h3,
    length_codeWord h4]

/-! ### Completeness and the size of the bounds -/

/-- The search over a number makes the projection of a computable relation enumerable. -/
theorem rePred_exists_nat {α : Type*} [Primcodable α] {p : α × ℕ → Prop} (h : ComputablePred p) :
    REPred fun a => ∃ n, p (a, n) := by
  obtain ⟨_, hp⟩ := h
  have search : Partrec fun a => Nat.rfind fun n => Part.some (decide (p (a, n))) :=
    Partrec.rfind hp.partrec
  refine search.dom_re.of_eq fun a => ?_
  simp [Nat.rfind_dom]

/-- The finite match-bounded systems are complete for the enumerable sets under many-one reductions. The
hypotheses are the strong form of the theorem of Berger and the algorithm of Geser, Hofbauer and Waldmann for
a given bound. -/
theorem matchBounded_complete
    (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L)
    (given : ComputablePred fun x : List (List ℕ × List ℕ) × ℕ => MatchBoundedBy (listSystem x.1) x.2) :
    REPred (fun R : List (List ℕ × List ℕ) => MatchBounded (listSystem R)) ∧
      ∀ p : ℕ → Prop, REPred p → p ≤₀ fun R : List (List ℕ × List ℕ) => MatchBounded (listSystem R) := by
  refine ⟨rePred_exists_nat given, fun p hp => (berger p hp).trans ?_⟩
  refine ⟨fun L => asLists (tileRules L), (primrec_asLists.comp primrec_tileRules).to_comp, fun L => ?_⟩
  change ¬ TilesPlane L ↔ MatchBounded (listSystem (asLists (tileRules L)))
  rw [listSystem_asLists, matchBounded_tileRules]

/-- No computable function of the number of rules bounds the least match bound of the match-bounded systems
with two letters on each side of each rule. -/
theorem no_computable_bound (berger : ¬ ComputablePred TilesPlane)
    (given : ComputablePred fun x : List ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => MatchBoundedBy (pairSystem x.1) x.2)
    {g : ℕ → ℕ} (hg : Computable g) :
    ∃ R : List ((ℕ × ℕ) × (ℕ × ℕ)), MatchBounded (pairSystem R) ∧
      ∀ c ≤ g R.length, ¬ MatchBoundedBy (pairSystem R) c := by
  by_contra none
  push_neg at none
  refine not_computable_matchBounded_two berger (ComputablePred.computable_of_manyOneReducible
    ⟨fun R => (R, g R.length), Computable.id.pair (hg.comp Computable.list_length), fun R => ?_⟩ given)
  constructor
  · intro h
    obtain ⟨c, hc, bound⟩ := none R h
    exact fun w v hv a ha => (bound w v hv a ha).trans hc
  · exact fun h => ⟨_, h⟩

/-! ### Classes between match-boundedness and its consequences -/

theorem left_ne_nil_of_mem_asLists {R : List ((ℕ × ℕ) × (ℕ × ℕ))} : ∀ p ∈ asLists R, p.1 ≠ [] := by
  intro p hp
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
  simp

/-- A class of finite systems is undecidable if it contains all match-bounded systems and all its members
terminate on cyclic words. -/
theorem barrier_cycles_lists (gk : InseparablePeriodic) (C : List (List ℕ × List ℕ) → Prop)
    (h1 : ∀ R, (∀ p ∈ R, p.1 ≠ []) → MatchBounded (listSystem R) → C R)
    (h2 : ∀ R, C R → TerminatesOnCycles (listSystem R)) : ¬ ComputablePred C := by
  intro hC
  refine barrier_cycles gk (fun R => C (asLists R)) (fun R h => ?_) (fun R h => ?_)
    (ComputablePred.computable_of_manyOneReducible ⟨asLists, primrec_asLists.to_comp, fun _ => Iff.rfl⟩ hC)
  · exact h1 _ left_ne_nil_of_mem_asLists (by rwa [listSystem_asLists])
  · simpa only [listSystem_asLists] using h2 _ h

/-- A class of finite systems is undecidable if it contains all match-bounded systems and all its members have
derivations of linear length. -/
theorem barrier_linear_lists (berger : ¬ ComputablePred TilesPlane) (C : List (List ℕ × List ℕ) → Prop)
    (h1 : ∀ R, (∀ p ∈ R, p.1 ≠ []) → MatchBounded (listSystem R) → C R)
    (h2 : ∀ R, C R → ∃ c : ℕ, ∀ (k : ℕ) (w v : List ℕ), Derives (listSystem R) k w v → k ≤ c * w.length) :
    ¬ ComputablePred C := by
  intro hC
  refine barrier_linear berger (fun R => C (asLists R)) (fun R h => ?_) (fun R h => ?_)
    (ComputablePred.computable_of_manyOneReducible ⟨asLists, primrec_asLists.to_comp, fun _ => Iff.rfl⟩ hC)
  · exact h1 _ left_ne_nil_of_mem_asLists (by rwa [listSystem_asLists])
  · simpa only [listSystem_asLists] using h2 _ h

/-! ### Equivalent properties of tile systems -/

/-- The inverse system of a finite tile set is change-bounded exactly if the set does not tile the plane. -/
theorem changeBounded_inverse_iff {V H : Type*} {W : Set (Tile V H)} (hW : W.Finite) :
    ChangeBounded (inverse (TileRule W)) ↔ ¬ Tiles W Set.univ := by
  rw [← tiles_turned_iff, ← changeBounded_iff (turned_finite hW)]
  exact exists_congr fun c => changeBoundedBy_inverse_iff W c

/-- The seven equivalent properties of the system of a finite tile set. The hypothesis is the theorem of Geser,
Hofbauer and Waldmann that match-bounded systems preserve regular languages. -/
theorem tiles_equivalences {V H : Type*} {W : Set (Tile V H)} (hW : W.Finite)
    (known : MatchBounded (TileRule W) → PreservesRegular (TileRule W)) :
    [¬ Tiles W Set.univ, MatchBounded (TileRule W), ChangeBounded (TileRule W),
      MatchBounded (inverse (TileRule W)), ChangeBounded (inverse (TileRule W)),
      ∃ C : ℕ, ∀ (k : ℕ) (w v : List (V ⊕ H)), Derives (TileRule W) k w v → k ≤ C * w.length,
      PreservesRegular (TileRule W)].TFAE := by
  tfae_have 2 ↔ 1 := matchBounded_iff hW
  tfae_have 3 ↔ 1 := changeBounded_iff hW
  tfae_have 4 ↔ 1 := matchBounded_inverse_iff hW
  tfae_have 5 ↔ 1 := changeBounded_inverse_iff hW
  tfae_have 6 ↔ 1 := linear_iff hW
  tfae_have 7 ↔ 1 := preservesRegular_iff hW known
  tfae_finish

/-! ### Top heights of tile systems -/

section TopHeights

variable {V H : Type*}

/-- The edge from the west color to the east color of each tile. -/
def RowEdge (W : Set (Tile V H)) (a b : V) : Prop := ∃ t ∈ W, t.west = a ∧ t.east = b

/-- The number of the tiles from which a path leads to the color `v`. -/
noncomputable def rowLevel (W : Set (Tile V H)) (v : V) : ℕ :=
  {t | t ∈ W ∧ ReflTransGen (RowEdge W) t.east v}.ncard

theorem rowLevel_le {W : Set (Tile V H)} (hW : W.Finite) (v : V) : rowLevel W v ≤ W.ncard :=
  Set.ncard_le_ncard (fun _ h => h.1) hW

/-- Each tile of a graph without a cycle raises the level. -/
theorem rowLevel_lt {W : Set (Tile V H)} (hW : W.Finite) (acyclic : ¬ ∃ v, TransGen (RowEdge W) v v)
    {t : Tile V H} (ht : t ∈ W) : rowLevel W t.west < rowLevel W t.east := by
  refine Set.ncard_lt_ncard ?_ (hW.subset fun _ h => h.1)
  refine ⟨fun s hs => ⟨hs.1, hs.2.tail ⟨t, ht, rfl, rfl⟩⟩, fun h => acyclic ?_⟩
  exact ⟨t.west, TransGen.head' ⟨t, ht, rfl, rfl⟩ (h ⟨ht, ReflTransGen.refl⟩).2⟩

/-- A word of north colors takes the vertical letter `a` to the vertical letter `b` and raises its top height
by `k`, in every context. -/
def Carry (W : Set (Tile V H)) (a b : V) (k : ℕ) : Prop :=
  ∃ N : List H, ∀ (x : HWord (V ⊕ H)) (h : ℕ) (y : HWord (V ⊕ H)), ∃ x' : HWord (V ⊕ H),
    ReflTransGen (TStep (TileRule W)) (x ++ (.inl a, h) :: (start (N.map .inr) ++ y))
      (x' ++ (.inl b, h + k) :: y)

theorem Carry.trans {W : Set (Tile V H)} {a b c : V} {k l : ℕ} (h : Carry W a b k) (h' : Carry W b c l) :
    Carry W a c (k + l) := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  refine ⟨N ++ N', fun x h y => ?_⟩
  obtain ⟨x1, r1⟩ := hN x h (start (N'.map .inr) ++ y)
  obtain ⟨x2, r2⟩ := hN' x1 (h + k) y
  refine ⟨x2, ?_⟩
  rw [List.map_append, start_append, List.append_assoc, ← Nat.add_assoc]
  exact r1.trans r2

theorem carry_tile {W : Set (Tile V H)} {t : Tile V H} (ht : t ∈ W) : Carry W t.west t.east 1 := by
  refine ⟨[t.north], fun x h y => ⟨x ++ [(.inr t.south, h + 1)], ReflTransGen.single ?_⟩⟩
  have := TStep.mk (TileRule.mk t ht) x (.inl t.west) h [(.inr t.north, 0)] y rfl
  simpa [start] using this

theorem exists_carry {W : Set (Tile V H)} {a b : V} (h : TransGen (RowEdge W) a b) :
    ∃ k, 1 ≤ k ∧ Carry W a b k := by
  induction h with
  | single e =>
    obtain ⟨t, ht, rfl, rfl⟩ := e
    exact ⟨1, le_rfl, carry_tile ht⟩
  | tail _ e ih =>
    obtain ⟨t, ht, rfl, rfl⟩ := e
    obtain ⟨k, hk, c⟩ := ih
    exact ⟨k + 1, by omega, c.trans (carry_tile ht)⟩

end TopHeights

/-- The system of a finite tile set is top-bounded exactly if the graph with an edge from the west color to the
east color of each tile has no cycle. -/
theorem topBounded_tileRule_iff {V H : Type*} {W : Set (Tile V H)} (hW : W.Finite) :
    TopBounded (TileRule W) ↔ ¬ ∃ v : V, TransGen (fun a b => ∃ t ∈ W, t.west = a ∧ t.east = b) v v := by
  constructor
  · rintro ⟨c, hc⟩ ⟨v, hv⟩
    obtain ⟨k, hk, once⟩ := exists_carry (W := W) hv
    have many : ∀ n, ∃ l, n < l ∧ Carry W v v l := by
      intro n
      induction n with
      | zero => exact ⟨k, hk, once⟩
      | succ n ih =>
        obtain ⟨l, hl, c⟩ := ih
        exact ⟨l + k, by omega, c.trans once⟩
    obtain ⟨l, hl, N, hN⟩ := many c
    obtain ⟨x, reach⟩ := hN [] 0 []
    have := hc (.inl v :: N.map .inr) _ (by simpa [start] using reach) (.inl v, l) (by simp)
    exact absurd this (by simpa using hl)
  · intro acyclic
    refine ⟨W.ncard, fun w v hv => ?_⟩
    have key : ∀ z ∈ v, z.2 ≤ W.ncard ∧ ∀ c, z.1 = .inl c → z.2 ≤ rowLevel W c := by
      induction hv with
      | refl =>
        intro z hz
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
        exact ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
      | tail _ st ih =>
        obtain ⟨⟨t, ht⟩, x, a, h, u, y, letters⟩ := st
        obtain ⟨rfl, -⟩ := List.cons.inj letters
        have low := (ih (.inl t.west, h) (by simp)).2 _ rfl
        have up := rowLevel_lt hW acyclic ht
        have top := rowLevel_le hW t.east
        simp only at low
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · rcases List.mem_append.1 hz with hz | hz
          · exact ih z (by simp [hz])
          · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl
            · exact ⟨by simp only; omega, fun c hc => by simp at hc⟩
            · refine ⟨by simp only; omega, fun c hc => ?_⟩
              obtain rfl := Sum.inl.inj hc
              simp only
              omega
        · exact ih z (by simp [hz])
    exact fun z hz => (key z hz).1

end ObservationBoundary.Meta.MatchBounds
