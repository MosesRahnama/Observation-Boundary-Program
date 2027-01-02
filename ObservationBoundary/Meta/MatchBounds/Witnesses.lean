/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatchBounds.Consequences
import ObservationBoundary.Meta.MatchBounds.Observer
import Mathlib.Computability.NFA

set_option autoImplicit false

/-!
# Witnesses for the absence of a match bound

A word is raised from a word `x` if steps with match heights lead from `x` with heights zero to a word with this
factor in which all letters of the factor have positive heights. A set of nonempty words in which each word is
raised from a word of the set is a witness: its words occur with arbitrarily large heights. The words of the
finite paths in a tiling of the plane form a witness with heights of at most two. No computable test for
witnesses finds all systems without a match bound, since these systems do not form an enumerable set.
-/

namespace ObservationBoundary.Meta.MatchBounds
open Relation

/-! ### Raised words -/

/-- The word `y` is raised from the word `x` with heights of at most `c`. Steps with match heights lead from `x`
with all heights zero to a word with the factor `y`. All letters of this factor have a height of at least one,
and no height is larger than `c`. -/
def RaisedFrom {α : Type*} (R : List α → List α → Prop) (c : ℕ) (x y : List α) : Prop :=
  ∃ p v q : HWord α, Relation.ReflTransGen (fun s t => MStep R s t ∧ ∀ a ∈ t, a.2 ≤ c) (start x) (p ++ v ++ q) ∧
    v.map Prod.fst = y ∧ ∀ a ∈ v, 1 ≤ a.2

/-- The word `v` has the letters of `u`, and each of its heights is larger by at least `n`. -/
def Lifted {α : Type*} (n : ℕ) (u v : HWord α) : Prop :=
  List.Forall₂ (fun a b => a.1 = b.1 ∧ a.2 + n ≤ b.2) u v

theorem Lifted.letters {α : Type*} {n : ℕ} {u v : HWord α} (h : Lifted n u v) :
    v.map Prod.fst = u.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [List.map_cons, List.map_cons, ih, e.1]

/-- A step from a word is possible from each word with larger heights, and the heights stay larger. -/
theorem Lifted.step {α : Type*} {R : List α → List α → Prop} {n : ℕ} {s s' t : HWord α} (h : Lifted n s s')
    (st : MStep R s t) : ∃ t', MStep R s' t' ∧ Lifted n t t' := by
  obtain ⟨rule, x, u, y, letters, m, mem, least⟩ := st
  obtain ⟨xu, y', rfl, hxu, hy⟩ := forall₂_append_split _ _ h
  obtain ⟨x', u', rfl, hx, hu⟩ := forall₂_append_split _ _ hxu
  have ne : u'.map Prod.snd ≠ [] := by
    intro e
    rw [List.map_eq_nil_iff] at e
    subst e
    cases hu
    simp at mem
  obtain ⟨m', mem', least'⟩ := exists_least _ ne
  have le : m + n ≤ m' := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 mem'
    obtain ⟨a, ha, -, h⟩ := forall₂_exists_left hu b hb
    exact (Nat.add_le_add_right (least _ (List.mem_map_of_mem ha)) n).trans h
  refine ⟨_, MStep.mk rule x' u' y' ((Lifted.letters hu).trans letters) m' mem' least', ?_⟩
  refine List.rel_append (List.rel_append hx ?_) hy
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun b _ => ⟨rfl, by simp only; omega⟩

/-- A witness is a set of nonempty words in which each word is raised from a word of the set. A system with a
witness has no match bound. -/
theorem not_matchBounded_of_witness {α : Type*} {R : List α → List α → Prop} {L : Set (List α)} (hL : L.Nonempty)
    (h0 : [] ∉ L) (h : ∀ y ∈ L, ∃ x ∈ L, ∃ c, RaisedFrom R c x y) : ¬ MatchBounded R := by
  rintro ⟨B, hB⟩
  -- Each word of the witness occurs as a factor with heights of at least `n`.
  have key : ∀ n, ∀ y ∈ L, ∃ (w : List α) (p v q : HWord α),
      ReflTransGen (MStep R) (start w) (p ++ v ++ q) ∧ v.map Prod.fst = y ∧ ∀ a ∈ v, n ≤ a.2 := by
    intro n
    induction n with
    | zero =>
      intro y _
      refine ⟨y, [], start y, [], ?_, by simp [start, Function.comp_def], fun _ _ => Nat.zero_le _⟩
      rw [List.nil_append, List.append_nil]
    | succ n ih =>
      intro y hy
      obtain ⟨x, hx, c, p, v, q, reach, hv, up⟩ := h y hy
      obtain ⟨w, p', u, q', reach', rfl, low⟩ := ih x hx
      obtain ⟨t, rt, lt⟩ : ∃ t, ReflTransGen (MStep R) u t ∧ Lifted n (p ++ v ++ q) t := by
        clear hv up
        generalize p ++ v ++ q = s at reach
        induction reach with
        | refl =>
          refine ⟨u, ReflTransGen.refl, ?_⟩
          rw [Lifted, start, List.map_map, List.forall₂_map_left_iff]
          exact List.forall₂_same.2 fun b hb => ⟨rfl, by simpa using low b hb⟩
        | tail _ st ih =>
          obtain ⟨t, rt, lt⟩ := ih
          obtain ⟨t', st', lt'⟩ := lt.step st.1
          exact ⟨t', rt.tail st', lt'⟩
      obtain ⟨pv, q1, rfl, hpv, -⟩ := forall₂_append_split _ _ lt
      obtain ⟨p1, v1, rfl, -, hv1⟩ := forall₂_append_split _ _ hpv
      refine ⟨w, p' ++ p1, v1, q1 ++ q', ?_, (Lifted.letters hv1).trans hv, fun b hb => ?_⟩
      · have := reach'.trans (reach_context rt p' q')
        simpa [List.append_assoc] using this
      · obtain ⟨a, ha, -, le⟩ := forall₂_exists_left hv1 b hb
        have := up a ha
        omega
  obtain ⟨y, hy⟩ := hL
  obtain ⟨w, p, v, q, reach, rfl, high⟩ := key (B + 1) y hy
  obtain _ | ⟨a, v⟩ := v
  · exact h0 hy
  · have h1 := hB w _ reach a (by simp)
    have h2 := high a List.mem_cons_self
    omega

/-! ### Paths in a tiling -/

/-- A step with match heights to a word with heights of at most `c`. -/
abbrev LowStep {α : Type*} (R : List α → List α → Prop) (c : ℕ) (s t : HWord α) : Prop :=
  MStep R s t ∧ ∀ a ∈ t, a.2 ≤ c

theorem low_context {α : Type*} {R : List α → List α → Prop} {c : ℕ} {u v : HWord α}
    (h : ReflTransGen (LowStep R c) u v) (p q : HWord α) (hp : ∀ a ∈ p, a.2 ≤ c) (hq : ∀ a ∈ q, a.2 ≤ c) :
    ReflTransGen (LowStep R c) (p ++ u ++ q) (p ++ v ++ q) := by
  refine ReflTransGen.lift (fun u => p ++ u ++ q) (fun s t st => ⟨st.1.context p q, fun a ha => ?_⟩) h
  rcases List.mem_append.1 ha with ha | ha
  · rcases List.mem_append.1 ha with ha | ha
    · exact hp a ha
    · exact st.2 a ha
  · exact hq a ha

/-- The letters of the edges of a path from the point `(a, b)`. The entry `true` is an edge upward, and `false`
is an edge to the right. The letter `A i j` belongs to the west side of the cell `(i, j)`, and `B i j` to its
north side. -/
def walk {T : Type*} (A B : ℤ → ℤ → T) : ℤ → ℤ → List Bool → List T
  | _, _, [] => []
  | a, b, true :: d => A (a - 1) b :: walk A B (a - 1) b d
  | a, b, false :: d => B a b :: walk A B a (b + 1) d

theorem walk_append {T : Type*} (A B : ℤ → ℤ → T) (d e : List Bool) : ∀ a b : ℤ,
    ∃ q, walk A B a b (d ++ e) = walk A B a b d ++ q := by
  induction d with
  | nil => exact fun a b => ⟨_, rfl⟩
  | cons s d ih =>
    intro a b
    cases s
    · obtain ⟨q, hq⟩ := ih a (b + 1)
      exact ⟨q, congrArg (List.cons _) hq⟩
    · obtain ⟨q, hq⟩ := ih (a - 1) b
      exact ⟨q, congrArg (List.cons _) hq⟩

/-- The step at one cell. -/
theorem low_cell {T : Type*} {R : List T → List T → Prop} {a b c d : T} (rule : R [a, b] [c, d]) {k l : ℕ}
    (hk : k ≤ 1) {y : HWord T} (hy : ∀ z ∈ y, z.2 ≤ 2) :
    LowStep R 2 ((a, k) :: (b, l) :: y) ((c, min k l + 1) :: (d, min k l + 1) :: y) := by
  have st := MStep.mk rule [] [(a, k), (b, l)] y rfl (min k l)
    (by rcases Nat.le_total k l with h | h <;> simp [h]) (by simp)
  refine ⟨by simpa using st, fun z hz => ?_⟩
  simp only [List.mem_cons] at hz
  rcases hz with rfl | rfl | hz
  · simp only; omega
  · simp only; omega
  · exact hy z hz

/-- The steps at the cells on the diagonal strip between a path and its translate by one cell to the upper left. -/
theorem low_sweep {T : Type*} {R : List T → List T → Prop} (A B : ℤ → ℤ → T)
    (h : ∀ i j, R [A i j, B i j] [B (i + 1) j, A i (j + 1)]) (d : List Bool) : ∀ (a b : ℤ) (k : ℕ), k ≤ 1 →
    ∃ v : HWord T, ReflTransGen (LowStep R 2) ((A a b, k) :: start (walk A B a b (d ++ [false]))) v ∧
      v.map Prod.fst = B (a + 1) b :: walk A B (a + 1) (b + 1) (d ++ [true]) ∧
      ∀ z ∈ v, 1 ≤ z.2 ∧ z.2 ≤ 2 := by
  have zero : ∀ w : List T, ∀ z ∈ start w, z.2 ≤ 2 := by
    intro w z hz
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
    exact Nat.zero_le _
  induction d with
  | nil =>
    intro a b k hk
    refine ⟨_, ReflTransGen.single (low_cell (h a b) hk (y := []) (by simp)), ?_, ?_⟩
    · simp [walk]
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> simp only <;> omega
  | cons s d ih =>
    intro a b k hk
    cases s
    · obtain ⟨v, reach, letters, high⟩ := ih a (b + 1) 1 le_rfl
      have first := low_cell (h a b) (l := 0) hk (zero (walk A B a (b + 1) (d ++ [false])))
      rw [Nat.min_zero] at first
      have rest := low_context reach [(B (a + 1) b, 1)] [] (by simp) (by simp)
      refine ⟨(B (a + 1) b, 1) :: v, ReflTransGen.head first (by simpa using rest), ?_, ?_⟩
      · rw [List.map_cons, letters]
        rfl
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨le_rfl, by simp⟩
        · exact high z hz
    · obtain ⟨v, reach, letters, high⟩ := ih (a - 1) b 0 (Nat.zero_le _)
      rw [sub_add_cancel] at letters
      obtain ⟨⟨c, g⟩, v, rfl, rfl, tail⟩ := List.map_eq_cons_iff.1 letters
      have rest := low_context reach [(A a b, k)] [] (by simp; omega) (by simp)
      have last := low_cell (h a b) (l := g) hk fun z hz => (high z (List.mem_cons_of_mem _ hz)).2
      refine ⟨_, ReflTransGen.tail (by simpa using rest) last, ?_, ?_⟩
      · rw [List.map_cons, List.map_cons, tail]
        simp only [List.cons_append, walk, add_sub_cancel_right]
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · simp only; omega
        · simp only; omega
        · exact high z (List.mem_cons_of_mem _ hz)

/-- The words of the nonempty finite paths in a tiling. -/
def pathWords {V H : Type*} (f : ℤ → ℤ → Tile V H) : Set (List (V ⊕ H)) :=
  {w | ∃ a b d, d ≠ [] ∧ w = walk (fun i j => .inl (f i j).west) (fun i j => .inr (f i j).north) a b d}

/-- The words of the nonempty finite paths in a tiling of the plane form a witness with heights of at most two. -/
theorem pathWords_witness {V H : Type*} {W : Set (Tile V H)} {f : ℤ → ℤ → Tile V H} (h1 : ∀ i j, f i j ∈ W)
    (h2 : ∀ i j, (f i j).east = (f i (j + 1)).west) (h3 : ∀ i j, (f i j).south = (f (i + 1) j).north) :
    (pathWords f).Nonempty ∧ [] ∉ pathWords f ∧
      ∀ y ∈ pathWords f, ∃ x ∈ pathWords f, RaisedFrom (TileRule W) 2 x y := by
  let A : ℤ → ℤ → V ⊕ H := fun i j => .inl (f i j).west
  let B : ℤ → ℤ → V ⊕ H := fun i j => .inr (f i j).north
  have rule : ∀ i j, TileRule W [A i j, B i j] [B (i + 1) j, A i (j + 1)] := by
    intro i j
    have := TileRule.mk (f i j) (h1 i j)
    rwa [h2 i j, h3 i j] at this
  refine ⟨⟨_, 0, 0, [true], by simp, rfl⟩, ?_, ?_⟩
  · rintro ⟨a, b, _ | ⟨s, d⟩, hd, e⟩
    · exact hd rfl
    · cases s <;> simp [walk] at e
  · rintro _ ⟨a, b, d, -, rfl⟩
    refine ⟨_, ⟨a, b - 1, true :: (d ++ [false]), by simp, rfl⟩, ?_⟩
    obtain ⟨v, reach, letters, high⟩ := low_sweep A B rule d (a - 1) (b - 1) 0 (Nat.zero_le _)
    obtain ⟨q, hq⟩ := walk_append A B d [true] a b
    rw [sub_add_cancel, sub_add_cancel, hq] at letters
    obtain ⟨z, v, rfl, -, letters⟩ := List.map_eq_cons_iff.1 letters
    obtain ⟨v, q', rfl, hv, -⟩ := List.map_eq_append_iff.1 letters
    exact ⟨[z], v, q', reach, hv, fun a ha => (high a (by simp [ha])).1⟩

/-- If a tile set tiles the plane, its system has a witness with heights of at most two. -/
theorem exists_witness_of_tiles {V H : Type*} {W : Set (Tile V H)} (h : Tiles W Set.univ) :
    ∃ L : Set (List (V ⊕ H)), L.Nonempty ∧ [] ∉ L ∧ ∀ y ∈ L, ∃ x ∈ L, RaisedFrom (TileRule W) 2 x y := by
  obtain ⟨f, h1, h2, h3⟩ := h
  exact ⟨pathWords f, pathWords_witness (fun i j => h1 i j trivial) (fun i j => h2 i j trivial trivial)
    fun i j => h3 i j trivial trivial⟩

/-! ### Computable tests for witnesses -/

/-- The union of two enumerable sets is enumerable. -/
theorem rePred_or {α : Type*} [Primcodable α] {p q : α → Prop} (hp : REPred p) (hq : REPred q) :
    REPred fun a => p a ∨ q a := by
  obtain ⟨k, hk, h⟩ := Partrec.merge' hp hq
  refine hk.dom_re.of_eq fun a => (h a).2.trans ?_
  simp [Part.assert]

/-- Let `test R k` be a computable relation that holds only for systems `R` without a match bound. Then the
systems without a match bound and without a number `k` with `test R k` do not form an enumerable set. In
particular such a system exists, and it can be chosen terminating with two letters on each side of each rule. -/
theorem not_rePred_without_witness (berger : ¬ ComputablePred TilesPlane)
    (given : ComputablePred fun x : List ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => MatchBoundedBy (pairSystem x.1) x.2)
    {test : List ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ → Prop}
    (computable : ComputablePred fun x : List ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => test x.1 x.2)
    (sound : ∀ R k, test R k → ¬ MatchBounded (pairSystem R)) :
    ¬ REPred fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) => ¬ MatchBounded (pairSystem R) ∧ ∀ k, ¬ test R k := by
  intro enum
  refine not_computable_matchBounded_two berger (ComputablePred.computable_iff_re_compl_re'.2
    ⟨rePred_exists_nat given, (rePred_or (rePred_exists_nat computable) enum).of_eq fun R => ?_⟩)
  constructor
  · rintro (⟨k, hk⟩ | ⟨h, -⟩)
    · exact sound R k hk
    · exact h
  · intro h
    by_cases hk : ∃ k, test R k
    · exact Or.inl hk
    · exact Or.inr ⟨h, not_exists.1 hk⟩

theorem exists_without_witness (berger : ¬ ComputablePred TilesPlane)
    (given : ComputablePred fun x : List ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => MatchBoundedBy (pairSystem x.1) x.2)
    {test : List ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ → Prop}
    (computable : ComputablePred fun x : List ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => test x.1 x.2)
    (sound : ∀ R k, test R k → ¬ MatchBounded (pairSystem R)) :
    ∃ L : List (ℕ × ℕ × ℕ × ℕ), TilesPlane L ∧ Terminates (pairSystem (tileRules L)) ∧
      ¬ MatchBounded (pairSystem (tileRules L)) ∧ ∀ k, ¬ test (tileRules L) k := by
  by_contra none
  have found : ∀ L, TilesPlane L → ∃ k, test (tileRules L) k := by
    intro L hL
    by_contra hk
    exact none ⟨L, hL, terminates_tileRules L, fun h => (matchBounded_tileRules L).1 h hL, not_exists.1 hk⟩
  -- Both the tile lists that tile the plane and the other tile lists would form enumerable sets.
  have code : Computable fun x : List (ℕ × ℕ × ℕ × ℕ) × ℕ => (tileRules x.1, x.2) :=
    (primrec_tileRules.to_comp.comp Computable.fst).pair Computable.snd
  have tiling : ComputablePred fun x : List (ℕ × ℕ × ℕ × ℕ) × ℕ => test (tileRules x.1) x.2 :=
    ComputablePred.computable_of_manyOneReducible ⟨_, code, fun _ => Iff.rfl⟩ computable
  have bounded : ComputablePred fun x : List (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      MatchBoundedBy (pairSystem (tileRules x.1)) x.2 :=
    ComputablePred.computable_of_manyOneReducible ⟨_, code, fun _ => Iff.rfl⟩ given
  refine berger (ComputablePred.computable_iff_re_compl_re'.2
    ⟨(rePred_exists_nat tiling).of_eq fun L => ⟨?_, found L⟩,
      (rePred_exists_nat bounded).of_eq fun L => matchBounded_tileRules L⟩)
  rintro ⟨k, hk⟩
  by_contra hL
  exact sound _ k hk ((matchBounded_tileRules L).2 hL)

/-! ### Regular witnesses for periodic tilings -/

/-- A function on the cells with the period `N` in both directions depends only on the cell modulo `N`. -/
theorem eq_of_periodic {T : Type*} {F : ℤ → ℤ → T} {N : ℕ}
    (hF : ∀ i j, F (i + N) j = F i j ∧ F i (j + N) = F i j) {i j i' j' : ℤ} (hi : (i : ZMod N) = i')
    (hj : (j : ZMod N) = j') : F i j = F i' j' := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hi
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hj
  have row : ∀ j, Function.Periodic (fun i => F i j) (N : ℤ) := fun j i => (hF i j).1
  have col : Function.Periodic (F i') (N : ℤ) := fun j => (hF i' j).2
  have e1 := (row j).int_mul k i
  have e2 := col.int_mul l j
  rw [show i' = i + k * N by linarith] at e2 ⊢
  rw [show j' = j + l * N by linarith]
  exact e1.symm.trans e2.symm

/-- The word of a path depends only on its first point modulo `N` and on its directions. -/
theorem walk_eq_of_periodic {T : Type*} {A B : ℤ → ℤ → T} {N : ℕ}
    (hA : ∀ i j, A (i + N) j = A i j ∧ A i (j + N) = A i j)
    (hB : ∀ i j, B (i + N) j = B i j ∧ B i (j + N) = B i j) (d : List Bool) :
    ∀ a b a' b' : ℤ, (a : ZMod N) = a' → (b : ZMod N) = b' → walk A B a b d = walk A B a' b' d := by
  induction d with
  | nil => intro a b a' b' _ _; rfl
  | cons s d ih =>
    intro a b a' b' ha hb
    cases s
    · exact congrArg₂ List.cons (eq_of_periodic hB ha hb) (ih _ _ _ _ ha (by push_cast; rw [hb]))
    · have ha' : ((a - 1 : ℤ) : ZMod N) = ((a' - 1 : ℤ) : ZMod N) := by push_cast; rw [ha]
      exact congrArg₂ List.cons (eq_of_periodic hA ha' hb) (ih _ _ _ _ ha' hb)

/-- The automaton for the words of the nonempty finite paths. A state is a point modulo `N` with a mark that
states if a letter was read. Each letter moves the point along an edge with this letter. -/
def pathAutomaton {T : Type*} (A B : ℤ → ℤ → T) (N : ℕ) : NFA T (Bool × ZMod N × ZMod N) where
  step s c := {t | t.1 = true ∧ ∃ a b : ℤ, s.2 = ((a : ZMod N), (b : ZMod N)) ∧
    (c = A (a - 1) b ∧ t.2 = (((a - 1 : ℤ) : ZMod N), (b : ZMod N)) ∨
      c = B a b ∧ t.2 = ((a : ZMod N), ((b + 1 : ℤ) : ZMod N)))}
  start := {s | s.1 = false}
  accept := {s | s.1 = true}

/-- The automaton accepts a word from a set of states exactly if the word belongs to a path from one of their
points. -/
theorem pathAutomaton_evalFrom {T : Type*} {A B : ℤ → ℤ → T} {N : ℕ}
    (hA : ∀ i j, A (i + N) j = A i j ∧ A i (j + N) = A i j)
    (hB : ∀ i j, B (i + N) j = B i j ∧ B i (j + N) = B i j) (w : List T) :
    ∀ S : Set (Bool × ZMod N × ZMod N), (∃ t, t.1 = true ∧ t ∈ (pathAutomaton A B N).evalFrom S w) ↔
      ∃ s ∈ S, ∃ (a b : ℤ) (d : List Bool), s.2 = ((a : ZMod N), (b : ZMod N)) ∧ w = walk A B a b d ∧
        (s.1 = true ∨ d ≠ []) := by
  induction w with
  | nil =>
    intro S
    rw [NFA.evalFrom_nil]
    constructor
    · rintro ⟨⟨m, x, y⟩, ht, hS⟩
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
      obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
      exact ⟨_, hS, a, b, [], rfl, rfl, Or.inl ht⟩
    · rintro ⟨s, hs, a, b, _ | ⟨_ | _, d⟩, -, e, h⟩
      · exact ⟨s, h.resolve_right fun h => h rfl, hs⟩
      · simp [walk] at e
      · simp [walk] at e
  | cons c w ih =>
    intro S
    rw [NFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨⟨m, t⟩, ht, a', b', d, rfl, rfl, -⟩
      obtain ⟨s, hs, -, a, b, e, ⟨rfl, et⟩ | ⟨rfl, et⟩⟩ := NFA.mem_stepSet.1 ht
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 et
        exact ⟨s, hs, a, b, true :: d, e,
          congrArg (List.cons _) (walk_eq_of_periodic hA hB d _ _ _ _ h1 h2), Or.inr (by simp)⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 et
        exact ⟨s, hs, a, b, false :: d, e,
          congrArg (List.cons _) (walk_eq_of_periodic hA hB d _ _ _ _ h1 h2), Or.inr (by simp)⟩
    · rintro ⟨s, hs, a, b, _ | ⟨_ | _, d⟩, e, hw, -⟩
      · simp [walk] at hw
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hw
        exact ⟨(true, _, _), NFA.mem_stepSet.2 ⟨s, hs, rfl, a, b, e, Or.inr ⟨rfl, rfl⟩⟩, a, b + 1, d, rfl, rfl,
          Or.inl rfl⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hw
        exact ⟨(true, _, _), NFA.mem_stepSet.2 ⟨s, hs, rfl, a, b, e, Or.inl ⟨rfl, rfl⟩⟩, a - 1, b, d, rfl, rfl,
          Or.inl rfl⟩

/-- The words of the nonempty finite paths in a periodic tiling form a regular language. -/
theorem isRegular_pathWords {V H : Type*} {f : ℤ → ℤ → Tile V H} {N : ℕ} (hN : 0 < N)
    (hf : ∀ i j, f (i + N) j = f i j ∧ f i (j + N) = f i j) :
    Language.IsRegular (pathWords f : Language (V ⊕ H)) := by
  classical
  haveI : NeZero N := ⟨hN.ne'⟩
  let A : ℤ → ℤ → V ⊕ H := fun i j => .inl (f i j).west
  let B : ℤ → ℤ → V ⊕ H := fun i j => .inr (f i j).north
  have hA : ∀ i j, A (i + N) j = A i j ∧ A i (j + N) = A i j := fun i j => by simp only [A, hf, and_self]
  have hB : ∀ i j, B (i + N) j = B i j ∧ B i (j + N) = B i j := fun i j => by simp only [B, hf, and_self]
  refine ⟨Set (Bool × ZMod N × ZMod N), inferInstance, (pathAutomaton A B N).toDFA, ?_⟩
  rw [NFA.toDFA_correct]
  ext w
  refine NFA.mem_accepts.trans ((pathAutomaton_evalFrom hA hB w _).trans ⟨?_, ?_⟩)
  · rintro ⟨s, hs, a, b, d, -, e, h⟩
    exact ⟨a, b, d, h.resolve_left fun h => Bool.false_ne_true (hs.symm.trans h), e⟩
  · rintro ⟨a, b, d, hd, e⟩
    exact ⟨(false, a, b), rfl, a, b, d, rfl, e, Or.inr hd⟩

/-- If a tile set has a periodic tiling of the plane, its system has a regular witness with heights of at most
two. -/
theorem exists_regular_witness_of_periodic {V H : Type*} {W : Set (Tile V H)} (h : TilesPeriodically W) :
    ∃ L : Language (V ⊕ H), L.IsRegular ∧ (∃ w, w ∈ L) ∧ [] ∉ L ∧ ∀ y ∈ L, ∃ x ∈ L, RaisedFrom (TileRule W) 2 x y := by
  obtain ⟨f, N, hN, h1, h2, h3, hf⟩ := h
  exact ⟨pathWords f, isRegular_pathWords hN hf, pathWords_witness h1 h2 h3⟩

end ObservationBoundary.Meta.MatchBounds
