/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatchBounds.WordSteps
import ObservationBoundary.Meta.OperationalInexpressibility.FiniteObserverRecurrence

set_option autoImplicit false

namespace ObservationBoundary.Meta.MatchBounds
open Relation
variable {V H : Type*}

/-!
# Termination on cyclic words and periodic tilings

A periodic tiling gives a cyclic staircase of tiles that moves to the right forever. Conversely an infinite
sequence of steps for a finite tile set contains a word twice. The steps between the two words are the cells
of a finite set, on which the right neighbor and the lower neighbor are two commuting permutations, and this
gives a periodic tiling. Match-bounded systems terminate on cyclic words, since every reachable cyclic word
with heights has all its powers as factors of reachable words. So no computable class lies between the
match-bounded systems and the systems that terminate on cyclic words.
-/

/-! ### A periodic tiling gives an infinite sequence -/

/-- Termination on cyclic words is the well-foundedness of the reversed step relation. -/
theorem terminatesOnCycles_iff_wf {α : Type*} {R : List α → List α → Prop} :
    TerminatesOnCycles R ↔ WellFounded (Function.swap (CycleStep R)) := by
  rw [WellFounded.wellFounded_iff_no_descending_seq]
  exact ⟨fun h => ⟨fun f => h ⟨f.1, f.2⟩⟩, fun h ⟨f, hf⟩ => h.false ⟨f, hf⟩⟩

/-- A chain of nonempty derivations is an infinite sequence of steps. -/
theorem not_terminatesOnCycles_of_chain {α : Type*} {R : List α → List α → Prop} (s : ℕ → Cycle α)
    (h : ∀ j, TransGen (CycleStep R) (s j) (s (j + 1))) : ¬ TerminatesOnCycles R := by
  rw [terminatesOnCycles_iff_wf]
  intro wf
  have wf' := wf.transGen
  rw [WellFounded.wellFounded_iff_no_descending_seq] at wf'
  exact wf'.false ⟨s, fun j => transGen_swap.2 (h j)⟩

/-- One step at each tile of a cyclic staircase. -/
theorem cycle_layer {W : Set (Tile V H)} (ts : List (Tile V H)) (hts : ∀ t ∈ ts, t ∈ W) :
    ∀ x : List (V ⊕ H), ReflTransGen (CycleStep (TileRule W))
      (↑(ts.flatMap (fun t => [Sum.inl t.west, Sum.inr t.north]) ++ x) : Cycle (V ⊕ H))
      (↑(ts.flatMap (fun t => [Sum.inr t.south, Sum.inl t.east]) ++ x) : Cycle (V ⊕ H)) := by
  induction ts with
  | nil => intro x; exact ReflTransGen.refl
  | cons t ts ih =>
    intro x
    have st := CycleStep.mk (TileRule.mk t (hts t List.mem_cons_self))
      (ts.flatMap (fun t => [Sum.inl t.west, Sum.inr t.north]) ++ x)
    have rest := ih (fun s hs => hts s (List.mem_cons_of_mem _ hs)) (x ++ [Sum.inr t.south, Sum.inl t.east])
    have rot : ∀ y : List (V ⊕ H), (↑(y ++ (x ++ [Sum.inr t.south, Sum.inl t.east])) : Cycle (V ⊕ H)) =
        ↑([Sum.inr t.south, Sum.inl t.east] ++ (y ++ x)) := by
      intro y
      rw [← List.append_assoc]
      exact Cycle.coe_eq_coe.2 List.isRotated_append
    rw [rot, rot] at rest
    exact ReflTransGen.head st rest

theorem not_terminatesOnCycles_of_periodic {W : Set (Tile V H)} (h : TilesPeriodically W) :
    ¬ TerminatesOnCycles (TileRule W) := by
  obtain ⟨f, N, hN, h1, h2, h3, h4⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  refine not_terminatesOnCycles_of_chain (fun j : ℕ => ↑((List.range (m + 1)).flatMap fun k : ℕ =>
    [(Sum.inl (f (-k) (j + k)).west : V ⊕ H), Sum.inr (f (-k) (j + k)).north])) fun j => ?_
  have e : (↑((List.range (m + 1)).flatMap fun k : ℕ =>
      [(Sum.inl (f (-k) ((j + 1 : ℕ) + k)).west : V ⊕ H), Sum.inr (f (-k) ((j + 1 : ℕ) + k)).north]) :
        Cycle (V ⊕ H)) =
      ↑((List.range (m + 1)).flatMap fun k : ℕ =>
        [(Sum.inr (f (-k) (j + k)).south : V ⊕ H), Sum.inl (f (-k) (j + k)).east]) := by
    have a1 : ∀ k : ℕ, (f (-k) ((j + 1 : ℕ) + k)).west = (f (-k) (j + k)).east := by
      intro k
      rw [h2]
      congr 2
      push_cast
      ring
    have a2 : ∀ k : ℕ, (f (-k) ((j + 1 : ℕ) + k)).north = (f (-(k + 1 : ℕ)) (j + (k + 1 : ℕ))).south := by
      intro k
      rw [h3]
      congr 2 <;> push_cast <;> ring
    have a3 : (f (-(m + 1 : ℕ)) (j + (m + 1 : ℕ))).south = (f (-(0 : ℕ)) (j + (0 : ℕ))).south := by
      rw [(h4 _ _).2, ← (h4 _ _).1]
      congr 2
      push_cast
      ring
    simp only [a1, a2]
    rw [peel (fun k : ℕ => (Sum.inr (f (-k) (j + k)).south : V ⊕ H))
      (fun k : ℕ => (Sum.inl (f (-k) (j + k)).east : V ⊕ H)) m, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [a3, List.append_assoc]
    refine Cycle.coe_eq_coe.2 (List.IsRotated.trans ?_ List.isRotated_append)
    rw [List.append_assoc]
    rfl
  beta_reduce
  rw [e]
  have key := cycle_layer (W := W) ((List.range m).map fun k : ℕ => f (-(k + 1 : ℕ)) (j + (k + 1 : ℕ)))
    (by
      intro t ht
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht
      exact h1 _ _) [Sum.inr (f (-(0 : ℕ)) (j + (0 : ℕ))).south, Sum.inl (f (-(0 : ℕ)) (j + (0 : ℕ))).east]
  have st := CycleStep.mk (TileRule.mk (f (-(0 : ℕ)) (j + (0 : ℕ))) (h1 _ _))
    (((List.range m).map fun k : ℕ => f (-(k + 1 : ℕ)) (j + (k + 1 : ℕ))).flatMap
      fun t => [Sum.inl t.west, Sum.inr t.north])
  rw [Cycle.coe_eq_coe.2 (List.isRotated_append (l := List.flatMap _ _)),
    Cycle.coe_eq_coe.2 (List.isRotated_append (l := List.flatMap _ _))] at key
  have fin := TransGen.head' st key
  rw [List.flatMap_map, List.flatMap_map] at fin
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons, List.flatMap_map, List.flatMap_map]
  exact fin

/-! ### An infinite sequence gives a periodic tiling -/

/-- The run of a system of tiles on a cyclic word with `n` positions. The step at time `t` puts the tile
`T t` at the positions `p t` and `p t + 1`. -/
structure Run (W : Set (Tile V H)) {n : ℕ} (p : ℕ → ZMod n) (w : ℕ → ZMod n → V ⊕ H) (T : ℕ → Tile V H) :
    Prop where
  mem : ∀ t, T t ∈ W
  west : ∀ t, w t (p t) = .inl (T t).west
  north : ∀ t, w t (p t + 1) = .inr (T t).north
  south : ∀ t, w (t + 1) (p t) = .inr (T t).south
  east : ∀ t, w (t + 1) (p t + 1) = .inl (T t).east
  rest : ∀ t q, p t ≠ q → p t + 1 ≠ q → w (t + 1) q = w t q

/-- The time `t` is the first time after `s` at which a step changes the letter at `q`. -/
def Next {n : ℕ} (p : ℕ → ZMod n) (q : ZMod n) (s t : ℕ) : Prop :=
  s < t ∧ (p t = q ∨ p t + 1 = q) ∧ ∀ t', s < t' → (p t' = q ∨ p t' + 1 = q) → t ≤ t'

theorem Next.exists {n : ℕ} {p : ℕ → ZMod n} {q : ZMod n} {s t : ℕ} (h : s < t)
    (ht : p t = q ∨ p t + 1 = q) : ∃ t, Next p q s t := by
  classical
  have ex : ∃ t, s < t ∧ (p t = q ∨ p t + 1 = q) := ⟨t, h, ht⟩
  exact ⟨Nat.find ex, (Nat.find_spec ex).1, (Nat.find_spec ex).2, fun t' h1 h2 => Nat.find_min' ex ⟨h1, h2⟩⟩

section Run

variable {W : Set (Tile V H)} {n : ℕ} {p : ℕ → ZMod n} {w : ℕ → ZMod n → V ⊕ H} {T : ℕ → Tile V H}

theorem Run.keep (hr : Run W p w T) {q : ZMod n} {s t : ℕ} (h : Next p q s t) : w t q = w (s + 1) q := by
  have key : ∀ m, s + 1 + m ≤ t → w (s + 1 + m) q = w (s + 1) q := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [← ih (by omega), ← add_assoc]
      have no : ¬ (p (s + 1 + m) = q ∨ p (s + 1 + m) + 1 = q) := fun hq => by
        have := h.2.2 (s + 1 + m) (by omega) hq
        omega
      exact hr.rest _ _ (fun hq => no (Or.inl hq)) (fun hq => no (Or.inr hq))
  have := key (t - (s + 1)) (by have := h.1; omega)
  rwa [Nat.add_sub_cancel' h.1] at this

/-- The letter on the east side of a tile is read next on the west side of a tile. -/
theorem Run.next_east (hr : Run W p w T) {s t : ℕ} (h : Next p (p s + 1) s t) :
    p t = p s + 1 ∧ (T s).east = (T t).west := by
  have k := hr.keep h
  rw [hr.east] at k
  rcases h.2.1 with e | e
  · rw [← e, hr.west] at k
    exact ⟨e, (Sum.inl.inj k).symm⟩
  · rw [← e, hr.north] at k
    exact absurd k (by simp)

/-- The letter on the south side of a tile is read next on the north side of a tile. -/
theorem Run.next_south (hr : Run W p w T) {s t : ℕ} (h : Next p (p s) s t) :
    p t + 1 = p s ∧ (T s).south = (T t).north := by
  have k := hr.keep h
  rw [hr.south] at k
  rcases h.2.1 with e | e
  · rw [← e, hr.west] at k
    exact absurd k (by simp)
  · rw [← e, hr.north] at k
    exact ⟨e, (Sum.inr.inj k).symm⟩

theorem Run.ne (hr : Run W p w T) (s : ℕ) : p s ≠ p s + 1 := by
  intro e
  have h := hr.west s
  rw [e, hr.north] at h
  exact absurd h (by simp)

/-- In a run with a periodic sequence of positions each position is changed at arbitrarily late times. -/
theorem Run.touched [NeZero n] (hr : Run W p w T) {k : ℕ} (hk : 0 < k) (hp : ∀ t, p (t + k) = p t)
    (q : ZMod n) (s : ℕ) : ∃ t, s < t ∧ (p t = q ∨ p t + 1 = q) := by
  have base : ∀ s, ∃ t, s < t ∧ (p t = p 0 ∨ p t + 1 = p 0) := by
    intro s
    have per : ∀ m, p (m * k) = p 0 := by
      intro m
      induction m with
      | zero => rw [zero_mul]
      | succ m ih => rw [Nat.succ_mul, hp, ih]
    exact ⟨(s + 1) * k, by nlinarith, Or.inl (per _)⟩
  have step : ∀ q, (∀ s, ∃ t, s < t ∧ (p t = q ∨ p t + 1 = q)) →
      ∀ s, ∃ t, s < t ∧ (p t = q + 1 ∨ p t + 1 = q + 1) := by
    intro q hq s
    obtain ⟨t1, h1, e | e⟩ := hq s
    · exact ⟨t1, h1, Or.inr (by rw [e])⟩
    · obtain ⟨t2, h2, e2⟩ := hq t1
      obtain ⟨t, ht⟩ := Next.exists h2 e2
      rw [← e] at ht
      have := (hr.next_east ht).1
      exact ⟨t, h1.trans ht.1, Or.inr (by rw [this, e])⟩
  have all : ∀ m : ℕ, ∀ s, ∃ t, s < t ∧ (p t = p 0 + m ∨ p t + 1 = p 0 + m) := by
    intro m
    induction m with
    | zero => simpa using base
    | succ m ih =>
      have := step _ ih
      simpa only [Nat.cast_succ, add_assoc] using this
  have := all (q - p 0).val s
  rwa [ZMod.natCast_val, ZMod.cast_id', id, add_sub_cancel] at this

end Run

/-- Two commuting injective maps on a finite set of tiles with matching sides give a periodic tiling. -/
theorem tilesPeriodically_of_maps {W : Set (Tile V H)} {X : Type*} [Finite X] (x0 : X) (T : X → Tile V H)
    (r d : X → X) (hr : Function.Injective r) (hd : Function.Injective d) (hc : ∀ x, d (r x) = r (d x))
    (hW : ∀ x, T x ∈ W) (h1 : ∀ x, (T x).east = (T (r x)).west) (h2 : ∀ x, (T x).south = (T (d x)).north) :
    TilesPeriodically W := by
  let ρ : Equiv.Perm X := Equiv.ofBijective r (Finite.injective_iff_bijective.1 hr)
  let δ : Equiv.Perm X := Equiv.ofBijective d (Finite.injective_iff_bijective.1 hd)
  have com : Commute δ ρ := Equiv.ext hc
  have e1 : ∀ x, ρ x = r x := fun _ => rfl
  have e2 : ∀ x, δ x = d x := fun _ => rfl
  refine ⟨fun i j => T ((δ ^ i * ρ ^ j) x0), Nat.card (Equiv.Perm X), Nat.card_pos, fun i j => hW _, ?_, ?_, ?_⟩
  · intro i j
    rw [h1, ← e1, ← Equiv.Perm.mul_apply, ← mul_assoc, ← (com.zpow_left i).eq, mul_assoc, ← zpow_one_add,
      add_comm 1 j]
  · intro i j
    rw [h2, ← e2, ← Equiv.Perm.mul_apply, ← mul_assoc, ← zpow_one_add, add_comm 1 i]
  · intro i j
    beta_reduce
    constructor
    · rw [zpow_add, zpow_natCast, pow_card_eq_one', mul_one]
    · rw [zpow_add, zpow_natCast, pow_card_eq_one', mul_one]

/-- An injective map that commutes with the translation by `k` is injective modulo `k`. -/
theorem mod_injective {g : ℕ → ℕ} {k : ℕ} (hg : Function.Injective g) (hk : ∀ s, g (s + k) = g s + k)
    {x y : ℕ} (h : g x % k = g y % k) : x % k = y % k := by
  have per : ∀ m s, g (s + k * m) = g s + k * m := by
    intro m
    induction m with
    | zero => intro s; simp
    | succ m ih => intro s; rw [Nat.mul_succ, ← add_assoc, hk, ih, add_assoc]
  have key : ∀ x y, g x ≤ g y → g x % k = g y % k → x % k = y % k := by
    intro x y hxy h
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hxy).1 h
    have : g y = g (x + k * m) := by rw [per]; omega
    rw [hg this, Nat.add_mul_mod_self_left]
  rcases le_total (g x) (g y) with a | a
  · exact key x y a h
  · exact (key y x a h.symm).symm

theorem mod_shift {g : ℕ → ℕ} {k : ℕ} (hk : ∀ s, g (s + k) = g s + k) (x : ℕ) : g (x % k) % k = g x % k := by
  have : Function.Periodic (fun s => g s % k) k := fun s => by simp only [hk, Nat.add_mod_right]
  exact this.map_mod_nat x

/-- A run that repeats gives a periodic tiling. The cells are the steps of one period. The right neighbor of a
step is the next step at its east letter, and the lower neighbor is the next step at its south letter. -/
theorem Run.tilesPeriodically {W : Set (Tile V H)} {n : ℕ} [NeZero n] {p : ℕ → ZMod n}
    {w : ℕ → ZMod n → V ⊕ H} {T : ℕ → Tile V H} (hr : Run W p w T) {k : ℕ} (hk : 0 < k)
    (hp : ∀ t, p (t + k) = p t) (hT : ∀ t, T (t + k) = T t) : TilesPeriodically W := by
  have ex : ∀ q s, ∃ t, Next p q s t := fun q s =>
    let ⟨_, h1, h2⟩ := hr.touched hk hp q s
    Next.exists h1 h2
  choose r r1 using fun s => ex (p s + 1) s
  choose d d1 using fun s => ex (p s) s
  have r2 := fun s => (hr.next_east (r1 s)).1
  have d2 := fun s => (hr.next_south (d1 s)).1
  have per : ∀ q s t t', Next p q s t → Next p q (s + k) t' → t' = t + k := by
    intro q s t t' h h'
    have a := h'.2.2 (t + k) (by have := h.1; omega) (by rw [hp]; exact h.2.1)
    have b := h'.1
    have c := h.2.2 (t' - k) (by omega) (by rw [← hp, Nat.sub_add_cancel (by omega)]; exact h'.2.1)
    omega
  have rk : ∀ s, r (s + k) = r s + k := fun s => per _ s _ _ (r1 s) (by have := r1 (s + k); rwa [hp] at this)
  have dk : ∀ s, d (s + k) = d s + k := fun s => per _ s _ _ (d1 s) (by have := d1 (s + k); rwa [hp] at this)
  have rinj : Function.Injective r := by
    have key : ∀ s s', s < s' → r s ≠ r s' := by
      intro s s' h e
      have a : p s' + 1 = p s + 1 := by rw [← r2, ← r2, e]
      have b := (r1 s).2.2 s' h (Or.inr a)
      have c := (r1 s').1
      omega
    intro s s' e
    rcases lt_trichotomy s s' with h | h | h
    · exact absurd e (key _ _ h)
    · exact h
    · exact absurd e.symm (key _ _ h)
  have dinj : Function.Injective d := by
    have key : ∀ s s', s < s' → d s ≠ d s' := by
      intro s s' h e
      have a : p s' = p s := (d2 s').symm.trans (e ▸ d2 s)
      have b := (d1 s).2.2 s' h (Or.inl a)
      have c := (d1 s').1
      omega
    intro s s' e
    rcases lt_trichotomy s s' with h | h | h
    · exact absurd e (key _ _ h)
    · exact h
    · exact absurd e.symm (key _ _ h)
  have com : ∀ s, d (r s) = r (d s) := by
    intro s
    have u0 : p (d (r s)) = p s := add_right_cancel ((d2 (r s)).trans (r2 s))
    have v0 : p (r (d s)) = p s := (r2 (d s)).trans (d2 s)
    have ne := hr.ne s
    have a1 : d s ≤ d (r s) := (d1 s).2.2 _ ((r1 s).1.trans (d1 (r s)).1) (Or.inl u0)
    have a2 : d s ≠ d (r s) := fun e => ne ((d2 s).symm.trans (by rw [e, u0]))
    have a3 : r (d s) ≤ d (r s) := (r1 (d s)).2.2 _ (lt_of_le_of_ne a1 a2) (Or.inl (by rw [u0, d2]))
    have b1 : r s ≤ r (d s) := (r1 s).2.2 _ ((d1 s).1.trans (r1 (d s)).1) (Or.inr (by rw [v0]))
    have b2 : r s ≠ r (d s) := fun e => ne (v0.symm.trans (by rw [← e, r2]))
    have b3 : d (r s) ≤ r (d s) := (d1 (r s)).2.2 _ (lt_of_le_of_ne b1 b2) (Or.inr (by rw [v0, r2]))
    exact le_antisymm b3 a3
  have Tk : ∀ s, T (s % k) = T s := fun s => (show Function.Periodic T k from hT).map_mod_nat s
  refine tilesPeriodically_of_maps (X := Fin k) ⟨0, hk⟩ (fun x => T x) (fun x => ⟨r x % k, Nat.mod_lt _ hk⟩)
    (fun x => ⟨d x % k, Nat.mod_lt _ hk⟩) ?_ ?_ ?_ (fun x => hr.mem x) ?_ ?_
  · intro x y e
    have := mod_injective rinj rk (Fin.mk.inj e)
    rw [Nat.mod_eq_of_lt x.2, Nat.mod_eq_of_lt y.2] at this
    exact Fin.ext this
  · intro x y e
    have := mod_injective dinj dk (Fin.mk.inj e)
    rw [Nat.mod_eq_of_lt x.2, Nat.mod_eq_of_lt y.2] at this
    exact Fin.ext this
  · intro x
    refine Fin.ext ?_
    simp only [mod_shift rk, mod_shift dk, com]
  · intro x
    simp only [Tk]
    exact (hr.next_east (r1 x)).2
  · intro x
    simp only [Tk]
    exact (hr.next_south (d1 x)).2

/-- The function `g` on the positions modulo `n` reads the cyclic word `c`. -/
def Reads {α : Type*} {n : ℕ} (g : ZMod n → α) (c : Cycle α) : Prop :=
  ∃ k : ZMod n, c = ↑((List.range n).map fun i : ℕ => g (k + i))

theorem reads_exists {α : Type*} (l : List α) [NeZero l.length] :
    ∃ g : ZMod l.length → α, Reads g (↑l : Cycle α) := by
  refine ⟨fun q => l[q.val]'(ZMod.val_lt q), 0, ?_⟩
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [Nat.mod_eq_of_lt h1]

theorem Reads.word {α : Type*} {n : ℕ} {g : ZMod n → α} {l : List α} (h : Reads g (↑l : Cycle α)) :
    ∃ k : ZMod n, l = (List.range n).map fun i : ℕ => g (k + i) := by
  obtain ⟨k, e⟩ := h
  obtain ⟨m, hm⟩ := Cycle.coe_eq_coe.1 e.symm
  refine ⟨k + m, ?_⟩
  rw [← hm]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_rotate]
  simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range, ZMod.natCast_mod]
  congr 1
  push_cast
  ring

/-- A step on a cyclic word changes the letters at two neighboring positions. -/
theorem Reads.step {W : Set (Tile V H)} {n : ℕ} {g : ZMod n → V ⊕ H} {c c' : Cycle (V ⊕ H)} (h : Reads g c)
    (st : CycleStep (TileRule W) c c') : ∃ (q : ZMod n) (t : Tile V H) (g' : ZMod n → V ⊕ H),
      Reads g' c' ∧ t ∈ W ∧ g q = .inl t.west ∧ g (q + 1) = .inr t.north ∧ g' q = .inr t.south ∧
        g' (q + 1) = .inl t.east ∧ ∀ q', q ≠ q' → q + 1 ≠ q' → g' q' = g q' := by
  classical
  obtain ⟨⟨t, ht⟩, x⟩ := st
  obtain ⟨k, e⟩ := h.word
  have len : x.length + 2 = n := by simpa using congrArg List.length e
  have get : ∀ i, (hi : i < n) → ([Sum.inl t.west, Sum.inr t.north] ++ x)[i]? = some (g (k + i)) := by
    intro i hi
    rw [e]
    simp [hi]
  have g0 : g k = .inl t.west := by simpa using (get 0 (by omega)).symm
  have g1 : g (k + 1) = .inr t.north := by simpa using (get 1 (by omega)).symm
  have ne : k + 1 ≠ k := fun a => by rw [a, g0] at g1; exact absurd g1 (by simp)
  refine ⟨k, t, fun q => if q = k then .inr t.south else if q = k + 1 then .inl t.east else g q,
    ⟨k, ?_⟩, ht, g0, g1, by simp, by simp [ne], fun q' h1 h2 => by simp [h1.symm, h2.symm]⟩
  congr 1
  refine List.ext_getElem (by simp [← len]) fun i h1 h2 => ?_
  match i, h1, h2 with
  | 0, _, _ => simp
  | 1, _, _ =>
    have ne' : (1 : ZMod n) ≠ 0 := fun a => ne (by rw [a, add_zero])
    simp [ne']
  | i + 2, h1, h2 =>
    have hi : i + 2 < n := by simpa using h2
    have n1 : k + ((i + 2 : ℕ) : ZMod n) ≠ k := fun a => by
      have := (ZMod.natCast_eq_zero_iff _ _).1 (add_eq_left.1 a)
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have n2 : k + ((i + 2 : ℕ) : ZMod n) ≠ k + 1 := fun a => by
      have a' : ((i + 1 : ℕ) : ZMod n) = 0 := by
        have := add_left_cancel a
        push_cast at this ⊢
        linear_combination this
      have := (ZMod.natCast_eq_zero_iff _ _).1 a'
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have := get (i + 2) hi
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ] at this
    simp only [List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
      if_neg n1, if_neg n2]
    exact (List.getElem_eq_iff _).2 this

/-- An infinite sequence of steps on cyclic words is a run. -/
theorem exists_run {W : Set (Tile V H)} {f : ℕ → Cycle (V ⊕ H)}
    (hf : ∀ t, CycleStep (TileRule W) (f t) (f (t + 1))) :
    ∃ (n : ℕ) (_ : NeZero n) (p : ℕ → ZMod n) (w : ℕ → ZMod n → V ⊕ H) (T : ℕ → Tile V H), Run W p w T := by
  obtain ⟨l, hl⟩ : ∃ l : List (V ⊕ H), (↑l : Cycle (V ⊕ H)) = f 0 := Quotient.exists_rep (f 0)
  have pos : l.length ≠ 0 := by
    have st := hf 0
    rw [← hl] at st
    intro h0
    rw [List.length_eq_zero_iff.1 h0] at st
    generalize f (0 + 1) = z' at st
    generalize hz : (↑([] : List (V ⊕ H)) : Cycle (V ⊕ H)) = z at st
    obtain ⟨⟨t, -⟩, x⟩ := st
    have := (Cycle.coe_eq_coe.1 hz).perm.length_eq
    simp at this
  haveI : NeZero l.length := ⟨pos⟩
  obtain ⟨g0, h0⟩ := reads_exists l
  rw [hl] at h0
  have ex : ∀ t (g : {g : ZMod l.length → V ⊕ H // Reads g (f t)}),
      ∃ (q : ZMod l.length) (a : Tile V H) (g' : {g : ZMod l.length → V ⊕ H // Reads g (f (t + 1))}),
        a ∈ W ∧ g.1 q = .inl a.west ∧ g.1 (q + 1) = .inr a.north ∧ g'.1 q = .inr a.south ∧
          g'.1 (q + 1) = .inl a.east ∧ ∀ q', q ≠ q' → q + 1 ≠ q' → g'.1 q' = g.1 q' := by
    intro t g
    obtain ⟨q, a, g', h1, h2⟩ := g.2.step (hf t)
    exact ⟨q, a, ⟨g', h1⟩, h2⟩
  choose q a g' h using ex
  let G : ∀ t, {g : ZMod l.length → V ⊕ H // Reads g (f t)} := fun t => Nat.rec ⟨g0, h0⟩ (fun t g => g' t g) t
  exact ⟨l.length, ⟨pos⟩, fun t => q t (G t), fun t => (G t).1, fun t => a t (G t),
    fun t => (h t (G t)).1, fun t => (h t (G t)).2.1, fun t => (h t (G t)).2.2.1, fun t => (h t (G t)).2.2.2.1,
    fun t => (h t (G t)).2.2.2.2.1, fun t => (h t (G t)).2.2.2.2.2⟩

/-- A run between two equal words can be repeated forever. -/
theorem Run.repeat {W : Set (Tile V H)} {n : ℕ} {p : ℕ → ZMod n} {w : ℕ → ZMod n → V ⊕ H}
    {T : ℕ → Tile V H} (hr : Run W p w T) {a k : ℕ} (hk : 0 < k) (e : w a = w (a + k)) :
    Run W (fun t => p (a + t % k)) (fun t => w (a + t % k)) (fun t => T (a + t % k)) := by
  have succ : ∀ t, w (a + (t + 1) % k) = w (a + t % k + 1) := by
    intro t
    have lt := Nat.mod_lt t hk
    by_cases h : t % k + 1 = k
    · have h0 : (t + 1) % k = 0 := by rw [← Nat.mod_add_mod, h, Nat.mod_self]
      rw [h0, add_zero, e, add_assoc, h]
    · have h0 : (t + 1) % k = t % k + 1 := by
        rw [← Nat.mod_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h0, add_assoc]
  exact ⟨fun t => hr.mem _, fun t => hr.west _, fun t => hr.north _,
    fun t => by rw [succ]; exact hr.south _, fun t => by rw [succ]; exact hr.east _,
    fun t q h1 h2 => by rw [succ]; exact hr.rest _ q h1 h2⟩

/-- A run with a finite set of tiles contains a word twice. -/
theorem Run.exists_eq {W : Set (Tile V H)} (hW : W.Finite) {n : ℕ} [NeZero n] {p : ℕ → ZMod n}
    {w : ℕ → ZMod n → V ⊕ H} {T : ℕ → Tile V H} (hr : Run W p w T) : ∃ a b, a < b ∧ w a = w b := by
  let S : Set (V ⊕ H) := Set.range (w 0) ∪ ((fun t => Sum.inr t.south) '' W ∪ (fun t => Sum.inl t.east) '' W)
  have hS : S.Finite := (Set.finite_range _).union ((hW.image _).union (hW.image _))
  have mem : ∀ t q, w t q ∈ S := by
    intro t
    induction t with
    | zero => exact fun q => Or.inl ⟨q, rfl⟩
    | succ t ih =>
      intro q
      by_cases h1 : p t = q
      · rw [← h1, hr.south]
        exact Or.inr (Or.inl ⟨_, hr.mem t, rfl⟩)
      · by_cases h2 : p t + 1 = q
        · rw [← h2, hr.east]
          exact Or.inr (Or.inr ⟨_, hr.mem t, rfl⟩)
        · rw [hr.rest t q h1 h2]
          exact ih q
  -- The cyclic word, read from a fixed position, is an observer of the times with finitely many values.
  have fin : Finite {g : ZMod n → V ⊕ H | ∀ q, g q ∈ S} := (Set.Finite.pi' fun _ => hS).to_subtype
  have := Fintype.ofFinite {g : ZMod n → V ⊕ H | ∀ q, g q ∈ S}
  obtain ⟨a, b, hab, -, e⟩ :=
    OperationalInexpressibility.FiniteObserverRecurrence.finite_observer_orbit_has_recurrence Nat.succ
      (fun t => (⟨w t, mem t⟩ : {g : ZMod n → V ⊕ H | ∀ q, g q ∈ S})) 0
  rw [Nat.succ_iterate, Nat.succ_iterate, zero_add, zero_add] at e
  exact ⟨a, b, hab, congrArg Subtype.val e⟩

theorem terminatesOnCycles_iff {W : Set (Tile V H)} (hW : W.Finite) :
    TerminatesOnCycles (TileRule W) ↔ ¬ TilesPeriodically W := by
  refine ⟨fun h hp => not_terminatesOnCycles_of_periodic hp h, ?_⟩
  rintro h ⟨f, hf⟩
  obtain ⟨n, _, p, w, T, hr⟩ := exists_run hf
  obtain ⟨a, b, hab, e⟩ := hr.exists_eq hW
  have hk : 0 < b - a := Nat.sub_pos_of_lt hab
  refine h ((hr.repeat hk (a := a) (by rw [Nat.add_sub_cancel' hab.le]; exact e)).tilesPeriodically hk ?_ ?_)
  · intro t
    simp only [Nat.add_mod_right]
  · intro t
    simp only [Nat.add_mod_right]

/-! ### Match-bounded systems -/

/-- One rewriting step on cyclic words passes through every renaming of the letters. -/
theorem CycleStep.map {α β : Type*} {R : List α → List α → Prop} {S : List β → List β → Prop} (σ : α → β)
    (h : ∀ l r, R l r → S (l.map σ) (r.map σ)) {u v : Cycle α} (st : CycleStep R u v) :
    CycleStep S (u.map σ) (v.map σ) := by
  obtain ⟨rule, x⟩ := st
  rw [Cycle.map_coe, Cycle.map_coe, List.map_append, List.map_append]
  exact CycleStep.mk (h _ _ rule) _

section Heights

variable {α : Type*} {R : List α → List α → Prop}

/-- Every power of the word `v` with heights is a factor of a word that is reachable from heights zero. -/
def Reached (R : List α → List α → Prop) (v : HWord α) : Prop :=
  ∀ n, ∃ (u : List α) (x y : HWord α), ReflTransGen (MStep R) (start u) (x ++ (List.replicate n v).flatten ++ y)

theorem Reached.start (w : List α) : Reached R (start w) := by
  intro n
  refine ⟨(List.replicate n w).flatten, [], [], ?_⟩
  have : MatchBounds.start (List.replicate n w).flatten = (List.replicate n (MatchBounds.start w)).flatten := by
    simp [MatchBounds.start, List.map_flatten]
  rw [this, List.nil_append, List.append_nil]

theorem flatten_rotate {γ : Type*} (a b : List γ) (n : ℕ) :
    (List.replicate (n + 1) (a ++ b)).flatten = a ++ (List.replicate n (b ++ a)).flatten ++ b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ (n := n), List.flatten_cons]
    simp only [List.append_assoc]

theorem Reached.rotate {v v' : HWord α} (h : Reached R v) (r : v ~r v') : Reached R v' := by
  obtain ⟨k, rfl⟩ := r
  intro n
  obtain ⟨u, x, y, hu⟩ := h (n + 1)
  rw [← List.take_append_drop (k % v.length) v, flatten_rotate, ← List.rotate_eq_drop_append_take_mod] at hu
  exact ⟨u, x ++ v.take (k % v.length), v.drop (k % v.length) ++ y, by simpa only [List.append_assoc] using hu⟩

/-- A step at a factor of `v` can be made in each copy of `v`. -/
theorem Reached.step {u s y : HWord α} (h : Reached R (u ++ y))
    (st : ∀ x z : HWord α, MStep R (x ++ u ++ z) (x ++ s ++ z)) : Reached R (s ++ y) := by
  have copies : ∀ (n : ℕ) (x z : HWord α), ReflTransGen (MStep R)
      (x ++ (List.replicate n (u ++ y)).flatten ++ z) (x ++ (List.replicate n (s ++ y)).flatten ++ z) := by
    intro n
    induction n with
    | zero => intro x z; exact ReflTransGen.refl
    | succ n ih =>
      intro x z
      have a := st x (y ++ (List.replicate n (u ++ y)).flatten ++ z)
      have b := ih (x ++ s ++ y) z
      rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons]
      simp only [List.append_assoc] at a b ⊢
      exact ReflTransGen.head a b
  intro n
  obtain ⟨w, x, z, hw⟩ := h n
  exact ⟨w, x, z, hw.trans (copies n x z)⟩

theorem Reached.le {v : HWord α} (h : Reached R v) {c : ℕ} (hc : MatchBoundedBy R c) : ∀ a ∈ v, a.2 ≤ c := by
  intro a ha
  obtain ⟨u, x, y, hu⟩ := h 1
  exact hc u _ hu a (by simp [ha])

/-- The sum of the numbers `g ^ (c - height)` over all letters. -/
def weight (g c : ℕ) (v : HWord α) : ℕ := (v.map fun a => g ^ (c - a.2)).sum

theorem weight_append (g c : ℕ) (u v : HWord α) : weight g c (u ++ v) = weight g c u + weight g c v := by
  simp [weight]

theorem weight_rotate (g c : ℕ) {u v : HWord α} (h : u ~r v) : weight g c u = weight g c v :=
  (h.perm.map _).sum_eq

/-- The weight of the cyclic word decreases in each step, so no infinite sequence starts at a reached word. -/
theorem acc_of_reached {c g : ℕ} (hl : ∀ l r, R l r → l ≠ []) (hg : ∀ l r, R l r → r.length < g)
    (hc : MatchBoundedBy R c) (N : ℕ) : ∀ v : HWord α, Reached R v → weight g c v = N →
      Acc (Function.swap (CycleStep R)) (↑(v.map Prod.fst) : Cycle α) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro v hv hN
    refine Acc.intro _ fun c' st => ?_
    change CycleStep R _ c' at st
    generalize hz : (↑(v.map Prod.fst) : Cycle α) = z at st
    obtain ⟨rule, x⟩ := st
    rename_i l r
    obtain ⟨k, hk⟩ := Cycle.coe_eq_coe.1 hz
    rw [← List.map_rotate] at hk
    obtain ⟨u, y, e, rfl, rfl⟩ := List.map_eq_append_iff.1 hk
    have rot : v ~r u ++ y := ⟨k, e⟩
    have hu : u ≠ [] := fun h => hl _ _ rule (by rw [h, List.map_nil])
    obtain ⟨a, ha, least⟩ : ∃ a ∈ u, ∀ b ∈ u, a.2 ≤ b.2 := by
      classical
      obtain ⟨a, ha, h⟩ := u.toFinset.exists_min_image Prod.snd (List.toFinset_nonempty_iff u |>.2 hu)
      exact ⟨a, List.mem_toFinset.1 ha, fun b hb => h b (List.mem_toFinset.2 hb)⟩
    have hv' : Reached R (r.map (fun b => (b, a.2 + 1)) ++ y) :=
      (hv.rotate rot).step fun x z => MStep.mk rule x u z rfl a.2 (List.mem_map_of_mem ha) fun n hn => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hn
        exact least b hb
    have lt : weight g c (r.map (fun b => (b, a.2 + 1)) ++ y) < N := by
      rw [← hN, weight_rotate g c rot, weight_append, weight_append]
      refine Nat.add_lt_add_right ?_ _
      have g0 : 0 < g := (Nat.zero_le _).trans_lt (hg _ _ rule)
      have h1 : g ^ (c - a.2) ≤ weight g c u := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => g ^ (c - a.2)) ha)
      refine lt_of_lt_of_le ?_ h1
      have h2 : weight g c (r.map fun b => (b, a.2 + 1)) = r.length * g ^ (c - (a.2 + 1)) := by
        simp [weight, List.map_map, Function.comp_def]
      rw [h2]
      rcases r with _ | ⟨b, r⟩
      · simpa using pow_pos g0 _
      · have h3 : a.2 + 1 ≤ c := hv'.le hc (b, a.2 + 1) (by simp)
        have h4 : c - a.2 = c - (a.2 + 1) + 1 := by omega
        rw [h4, pow_succ, mul_comm]
        exact Nat.mul_lt_mul_of_pos_left (hg _ _ rule) (pow_pos g0 _)
    have := ih _ lt _ hv' rfl
    rwa [List.map_append, List.map_map, show (Prod.fst ∘ fun b : α => (b, a.2 + 1)) = id from rfl, List.map_id]
      at this

theorem terminatesOnCycles_of_matchBoundedBy {c g : ℕ} (hl : ∀ l r, R l r → l ≠ [])
    (hg : ∀ l r, R l r → r.length < g) (hc : MatchBoundedBy R c) : TerminatesOnCycles R := by
  rw [terminatesOnCycles_iff_wf]
  refine ⟨fun z => ?_⟩
  induction z using Quotient.inductionOn with
  | _ w =>
    have := acc_of_reached hl hg hc _ (start w) (Reached.start w) rfl
    rwa [start, List.map_map, show (Prod.fst ∘ fun a : α => (a, 0)) = id from rfl, List.map_id] at this

end Heights

theorem terminatesOnCycles_of_matchBounded {R : List (List ℕ × List ℕ)} (hl : ∀ p ∈ R, p.1 ≠ [])
    (h : MatchBounded (listSystem R)) : TerminatesOnCycles (listSystem R) := by
  obtain ⟨c, hc⟩ := h
  refine terminatesOnCycles_of_matchBoundedBy (g := (R.map fun p => p.2.length).sum + 1)
    (fun l r hr => hl (l, r) hr) (fun l r hr => ?_) hc
  exact Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem (f := fun p => p.2.length) hr))

/-! ### Undecidability -/

/-- No computable test separates the finite tile sets without a tiling of the plane from the finite tile
sets with a periodic tiling. This is the theorem of Gurevich and Koryakov for total tests. -/
def InseparablePeriodic : Prop :=
  ¬ ∃ P : List (ℕ × ℕ × ℕ × ℕ) → Prop, ComputablePred P ∧ (∀ L, ¬ TilesPlane L → P L) ∧
    ∀ L, TilesPeriodically (tileSet L) → ¬ P L

/-- The rules of a list of tiles with a periodic tiling do not terminate on cyclic words. -/
theorem not_terminatesOnCycles_tileRules {L : List (ℕ × ℕ × ℕ × ℕ)} (h : TilesPeriodically (tileSet L)) :
    ¬ TerminatesOnCycles (pairSystem (tileRules L)) := by
  have hn := not_terminatesOnCycles_of_periodic h
  rw [TerminatesOnCycles, not_not] at hn ⊢
  obtain ⟨f, hf⟩ := hn
  refine ⟨fun n => (f n).map (Sum.elim (2 * ·) (2 * · + 1)), fun n => (hf n).map _ ?_⟩
  rintro _ _ ⟨t, ht⟩
  exact ⟨_, List.mem_map_of_mem ht, by simp, by simp⟩

theorem barrier_cycles (gk : InseparablePeriodic) (C : List ((ℕ × ℕ) × (ℕ × ℕ)) → Prop)
    (h1 : ∀ R, MatchBounded (pairSystem R) → C R) (h2 : ∀ R, C R → TerminatesOnCycles (pairSystem R)) :
    ¬ ComputablePred C := by
  intro hC
  refine gk ⟨fun L => C (tileRules L), ?_, fun L hL => h1 _ ((matchBounded_tileRules L).2 hL),
    fun L hL hc => not_terminatesOnCycles_tileRules hL (h2 _ hc)⟩
  exact ComputablePred.computable_of_manyOneReducible ⟨tileRules, primrec_tileRules.to_comp, fun _ => Iff.rfl⟩ hC

theorem not_computable_terminatesOnCycles (gk : InseparablePeriodic) :
    ¬ ComputablePred fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) => TerminatesOnCycles (pairSystem R) := by
  refine barrier_cycles gk _ (fun R h => ?_) fun _ h => h
  rw [← listSystem_asLists] at h ⊢
  refine terminatesOnCycles_of_matchBounded (fun p hp => ?_) h
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
  simp

end ObservationBoundary.Meta.MatchBounds
