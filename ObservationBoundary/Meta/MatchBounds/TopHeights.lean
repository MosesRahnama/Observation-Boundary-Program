/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatchBounds.TileSystems

set_option autoImplicit false

/-!
# Undecidability of top-boundedness for string rewriting systems

In a rewrite step with top heights, every new letter receives the height of the first replaced letter plus
one. A Turing machine as a finite transition table defines a length-preserving string rewriting system. If
the machine is mortal, compactness gives a common bound on all run lengths and on all reachable top heights.
If the machine has an infinite run, the system for the disjoint union of the machine and its mirror image
reaches arbitrarily large top heights. By reduction from the immortality problem, top-boundedness is
undecidable for finite length-preserving string rewriting systems.
-/

namespace ObservationBoundary.Meta.MatchBounds

open Relation Filter

/-- A step with top heights: each new letter gets the height of the first replaced letter plus one. -/
inductive TStep {α : Type*} (R : List α → List α → Prop) : HWord α → HWord α → Prop
  | mk {l r : List α} (rule : R l r) (x : HWord α) (a : α) (h : ℕ) (u y : HWord α)
      (letters : a :: u.map Prod.fst = l) :
      TStep R (x ++ (a, h) :: u ++ y) (x ++ r.map (fun b => (b, h + 1)) ++ y)

/-- All top heights that are reachable from heights zero are at most `c`. -/
def TopBoundedBy {α : Type*} (R : List α → List α → Prop) (c : ℕ) : Prop :=
  ∀ (w : List α) (v : HWord α), Relation.ReflTransGen (TStep R) (start w) v → ∀ a ∈ v, a.2 ≤ c

def TopBounded {α : Type*} (R : List α → List α → Prop) : Prop := ∃ c, TopBoundedBy R c

/-- A Turing machine as a finite table. An entry `((q, a), (b, right, p))` states: in the state `q` on the
letter `a` the machine writes `b`, moves to the right if `right` is true and to the left otherwise, and
enters the state `p`. The first entry for `(q, a)` counts. -/
abbrev Machine := List ((ℕ × ℕ) × (ℕ × Bool × ℕ))

/-- A configuration: state, tape, position of the head. -/
structure Config where
  state : ℕ
  tape : ℤ → ℕ
  pos : ℤ

/-- One step of the machine. -/
def Machine.next (M : Machine) (C : Config) : Option Config :=
  (List.lookup (C.state, C.tape C.pos) M).map fun e =>
    ⟨e.2.2, Function.update C.tape C.pos e.1, if e.2.1 then C.pos + 1 else C.pos - 1⟩

/-- Every run from every configuration is finite. -/
def Machine.Mortal (M : Machine) : Prop := ¬ ∃ C : ℕ → Config, ∀ n, M.next (C n) = some (C (n + 1))

section Compactness

theorem mem_of_lookup_eq_some {α β : Type*} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {L : List (α × β)}, List.lookup k L = some v → (k, v) ∈ L
  | [], h => by simp [List.lookup] at h
  | p :: L, h => by
    simp only [List.lookup] at h
    rcases hk : (k == p.1) with _ | _
    · rw [hk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)
    · rw [hk] at h
      obtain rfl : k = p.1 := beq_iff_eq.1 hk
      obtain rfl : p.2 = v := Option.some.inj h
      exact List.mem_cons_self

theorem lookup_eq_none_of_forall_ne {α β : Type*} [BEq α] [LawfulBEq α] {k : α} :
    ∀ {L : List (α × β)}, (∀ p ∈ L, k ≠ p.1) → List.lookup k L = none
  | [], _ => rfl
  | p :: L, h => by
    have hne : (k == p.1) = false := beq_false_of_ne (h p List.mem_cons_self)
    simp [List.lookup, hne, lookup_eq_none_of_forall_ne (fun q hq => h q (List.mem_cons_of_mem _ hq))]

/-- Strict upper bound on all states and letters occurring in the table `M`. -/
def Machine.bound (M : Machine) : ℕ :=
  M.foldr (fun e m => max (max e.1.1 (max e.1.2 (max e.2.1 e.2.2.2)) + 1) m) 0

theorem Machine.lt_bound_of_mem {M : Machine} {e : (ℕ × ℕ) × (ℕ × Bool × ℕ)} (he : e ∈ M) :
    e.1.1 < M.bound ∧ e.1.2 < M.bound ∧ e.2.1 < M.bound ∧ e.2.2.2 < M.bound := by
  induction M with
  | nil => simp at he
  | cons x xs ih =>
    change _ < max _ (Machine.bound xs) ∧ _ < max _ (Machine.bound xs) ∧
      _ < max _ (Machine.bound xs) ∧ _ < max _ (Machine.bound xs)
    rcases List.mem_cons.1 he with rfl | hmem
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    · obtain ⟨h1, h2, h3, h4⟩ := ih hmem
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Maps all numbers outside the table bound to one extra symbol `B`. -/
def clamp (B x : ℕ) : ℕ := if x < B then x else B

theorem clamp_mem_range (B x : ℕ) : clamp B x ∈ List.range (B + 1) := by
  simp only [clamp, List.mem_range]
  split_ifs <;> omega

theorem clamp_eq_of_lt {B x : ℕ} (h : x < B) : clamp B x = x := if_pos h

theorem lookup_clamp (M : Machine) (q a : ℕ) :
    List.lookup (clamp M.bound q, clamp M.bound a) M = List.lookup (q, a) M := by
  by_cases hq : q < M.bound
  · by_cases ha : a < M.bound
    · rw [clamp_eq_of_lt hq, clamp_eq_of_lt ha]
    · have h1 : List.lookup (clamp M.bound q, clamp M.bound a) M = none := by
        refine lookup_eq_none_of_forall_ne fun e he h => ?_
        have hb := (M.lt_bound_of_mem he).2.1
        have hc : clamp M.bound a = M.bound := if_neg ha
        have := congrArg Prod.snd h
        omega
      have h2 : List.lookup (q, a) M = none := by
        refine lookup_eq_none_of_forall_ne fun e he h => ?_
        have hb := (M.lt_bound_of_mem he).2.1
        have := congrArg Prod.snd h
        omega
      rw [h1, h2]
  · have h1 : List.lookup (clamp M.bound q, clamp M.bound a) M = none := by
      refine lookup_eq_none_of_forall_ne fun e he h => ?_
      have hb := (M.lt_bound_of_mem he).1
      have hc : clamp M.bound q = M.bound := if_neg hq
      have := congrArg Prod.fst h
      omega
    have h2 : List.lookup (q, a) M = none := by
      refine lookup_eq_none_of_forall_ne fun e he h => ?_
      have hb := (M.lt_bound_of_mem he).1
      have := congrArg Prod.fst h
      omega
    rw [h1, h2]

/-- Shifts the head by `s` and clamps all states and tape letters to `M.bound`. -/
def normConfig (B : ℕ) (s : ℤ) (C : Config) : Config :=
  ⟨clamp B C.state, fun z => clamp B (C.tape (z + s)), C.pos - s⟩

theorem next_normConfig (M : Machine) (s : ℤ) (C : Config) :
    M.next (normConfig M.bound s C) = (M.next C).map (normConfig M.bound s) := by
  simp only [Machine.next, normConfig, sub_add_cancel, lookup_clamp, Option.map_map]
  rcases h : List.lookup (C.state, C.tape C.pos) M with _ | e
  · rfl
  · simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
    dsimp only [normConfig]
    simp only [Config.mk.injEq]
    obtain ⟨_, _, hb, hp⟩ := M.lt_bound_of_mem (mem_of_lookup_eq_some h)
    refine ⟨(clamp_eq_of_lt hp).symm, ?_, ?_⟩
    · funext z
      by_cases hz : z = C.pos - s
      · have hzs : z + s = C.pos := by omega
        rw [hz, Function.update_self, sub_add_cancel, Function.update_self, clamp_eq_of_lt hb]
      · have hzs : z + s ≠ C.pos := by omega
        rw [Function.update_of_ne hz, Function.update_of_ne hzs]
    · split_ifs <;> ring

/-- Iterated transition of a machine. -/
def iterNext (M : Machine) : ℕ → Config → Option Config
  | 0, C => some C
  | k + 1, C => (M.next C).bind (iterNext M k)

theorem iterNext_succ_right (M : Machine) : ∀ (k : ℕ) (C : Config),
    iterNext M (k + 1) C = (iterNext M k C).bind M.next
  | 0, C => by
    simp only [iterNext, Option.bind_some]
    cases M.next C <;> rfl
  | k + 1, C => by
    simp only [iterNext]
    rcases M.next C with _ | C'
    · rfl
    · simpa using iterNext_succ_right M k C'

theorem iterNext_of_steps (M : Machine) : ∀ {k : ℕ} {D : ℕ → Config},
    (∀ i < k, M.next (D i) = some (D (i + 1))) → iterNext M k (D 0) = some (D k)
  | 0, _, _ => rfl
  | k + 1, D, h => by
    rw [iterNext_succ_right, iterNext_of_steps M (fun i hi => h i (by omega))]
    simpa using h k (by omega)

theorem iterNext_congr (M : Machine) : ∀ (k : ℕ) {C₁ C₂ : Config},
    C₁.state = C₂.state → C₁.pos = C₂.pos →
    (∀ z : ℤ, C₁.pos - k < z → z < C₁.pos + k → C₁.tape z = C₂.tape z) →
    (iterNext M k C₁).isSome = (iterNext M k C₂).isSome
  | 0, _, _, _, _, _ => rfl
  | k + 1, C₁, C₂, hst, hpos, htape => by
    have hcur : C₁.tape C₁.pos = C₂.tape C₂.pos := by
      rw [← hpos]
      exact htape C₁.pos (by push_cast; omega) (by push_cast; omega)
    rw [iterNext, iterNext, Machine.next, Machine.next, hst, hcur, hpos]
    rcases List.lookup (C₂.state, C₂.tape C₂.pos) M with _ | ⟨b, dir, p⟩
    · rfl
    · simp only [Option.map_some, Option.bind_some]
      refine iterNext_congr M k rfl rfl ?_
      intro z hz1 hz2
      dsimp only at hz1 hz2 ⊢
      rw [hpos] at htape
      by_cases hz : z = C₂.pos
      · subst hz
        simp [Function.update]
      · rw [Function.update_of_ne hz, Function.update_of_ne hz]
        cases dir
        · rw [if_neg Bool.false_ne_true] at hz1 hz2
          exact htape z (by push_cast; omega) (by push_cast; omega)
        · rw [if_pos rfl] at hz1 hz2
          exact htape z (by push_cast; omega) (by push_cast; omega)

/-- Compactness for mortal machines: one number bounds the lengths of all finite runs. -/
theorem Machine.Mortal.exists_run_bound {M : Machine} (hM : M.Mortal) :
    ∃ N : ℕ, ∀ (n : ℕ) (C : ℕ → Config), (∀ k < n, M.next (C k) = some (C (k + 1))) → n ≤ N := by
  by_contra hnb
  push_neg at hnb
  have hex : ∀ m : ℕ, ∃ C : ℕ → Config, ∀ k < m, M.next (C k) = some (C (k + 1)) := by
    intro m
    obtain ⟨n, C, hC, hmn⟩ := hnb m
    exact ⟨C, fun k hk => hC k (by omega)⟩
  choose C hC using hex
  let B := M.bound
  let D : ℕ → ℕ → Config := fun m k => normConfig B (C m 0).pos (C m k)
  have hD : ∀ m k, k < m → M.next (D m k) = some (D m (k + 1)) := by
    intro m k hk
    dsimp [D]
    rw [next_normConfig, hC m k hk]
    rfl
  let S : Set ℕ := {x | x ∈ List.range (B + 1)}
  have hS : S.Finite := List.finite_toSet (List.range (B + 1))
  let U := hyperfilter ℕ
  have hq : ∃ q₀ ∈ S, ∀ᶠ m : ℕ in (U : Filter ℕ), (D m 0).state = q₀ := by
    refine (Ultrafilter.eventually_exists_mem_iff hS).1 (Filter.Eventually.of_forall fun m => ?_)
    exact ⟨(D m 0).state, clamp_mem_range B _, rfl⟩
  obtain ⟨q₀, -, hq₀⟩ := hq
  have ht : ∀ z : ℤ, ∃ a ∈ S, ∀ᶠ m : ℕ in (U : Filter ℕ), (D m 0).tape z = a := by
    intro z
    refine (Ultrafilter.eventually_exists_mem_iff hS).1 (Filter.Eventually.of_forall fun m => ?_)
    exact ⟨(D m 0).tape z, clamp_mem_range B _, rfl⟩
  choose t₀ _ ht₀ using ht
  have hwin : ∀ k : ℕ, ∀ᶠ m : ℕ in (U : Filter ℕ),
      ∀ z : ℤ, -(k : ℤ) ≤ z → z ≤ (k : ℤ) → (D m 0).tape z = t₀ z := by
    intro k
    induction k with
    | zero =>
      filter_upwards [ht₀ 0] with m hm z hz1 hz2
      have : z = 0 := by omega
      subst this
      exact hm
    | succ k ih =>
      filter_upwards [ih, ht₀ (-((k + 1 : ℕ) : ℤ)), ht₀ ((k + 1 : ℕ) : ℤ)] with m h1 h2 h3 z hz1 hz2
      by_cases hleft : z = -((k + 1 : ℕ) : ℤ)
      · subst hleft; exact h2
      · by_cases hright : z = ((k + 1 : ℕ) : ℤ)
        · subst hright; exact h3
        · exact h1 z (by push_cast at hz1 hleft; omega) (by push_cast at hz2 hright; omega)
  let C₀ : Config := ⟨q₀, t₀, 0⟩
  have hisSome : ∀ k : ℕ, (iterNext M k C₀).isSome = true := by
    intro k
    have hbig : ∀ᶠ m : ℕ in (U : Filter ℕ), k ≤ m :=
      Nat.hyperfilter_le_atTop (eventually_atTop.2 ⟨k, fun _ h => h⟩)
    obtain ⟨m, hkm, hqm, htm⟩ := (hbig.and (hq₀.and (hwin k))).exists
    have hstep : iterNext M k (D m 0) = some (D m k) :=
      iterNext_of_steps M (fun i hi => hD m i (by omega))
    have hpos : (D m 0).pos = 0 := by simp [D, normConfig]
    have hcong := iterNext_congr M k (C₁ := C₀) (C₂ := D m 0) hqm.symm hpos.symm
      (fun z hz1 hz2 => (htm z (by dsimp [C₀] at hz1; omega) (by dsimp [C₀] at hz2; omega)).symm)
    rw [hcong, hstep]
    rfl
  let G : ℕ → Config := fun k => (iterNext M k C₀).getD C₀
  have hG : ∀ k : ℕ, iterNext M k C₀ = some (G k) := by
    intro k
    obtain ⟨Ck, hCk⟩ := Option.isSome_iff_exists.1 (hisSome k)
    simp [G, hCk]
  refine hM ⟨G, fun k => ?_⟩
  have := iterNext_succ_right M k C₀
  rw [hG (k + 1), hG k, Option.bind_some] at this
  exact this.symm

end Compactness

section System

/-- Encoding of a machine state `q` as a letter `3 * q`. -/
def stSym (q : ℕ) : ℕ := 3 * q

/-- Encoding of a left-side tape letter `a` as `3 * a + 1`. -/
def leftSym (a : ℕ) : ℕ := 3 * a + 1

/-- Encoding of a right-side tape letter `a` as `3 * a + 2`. -/
def rightSym (a : ℕ) : ℕ := 3 * a + 2

/-- Tape letters occurring in the table `M`. -/
def Machine.letters (M : Machine) : List ℕ :=
  M.flatMap fun e => [e.1.2, e.2.1]

theorem mem_letters_of_lookup {M : Machine} {q a : ℕ} {val : ℕ × Bool × ℕ}
    (h : List.lookup (q, a) M = some val) : a ∈ M.letters ∧ val.1 ∈ M.letters := by
  have hm := mem_of_lookup_eq_some h
  exact ⟨List.mem_flatMap.2 ⟨((q, a), val), hm, by simp⟩,
    List.mem_flatMap.2 ⟨((q, a), val), hm, by simp⟩⟩

/-- The rules generated by one active table entry `(q, a) ↦ (b, right, p)`. -/
def entryRules (letters : List ℕ) (k : ℕ × ℕ) (val : ℕ × Bool × ℕ) : List (List ℕ × List ℕ) :=
  if val.2.1 then
    [([stSym k.1, rightSym k.2], [leftSym val.1, stSym val.2.2])]
  else
    letters.map fun c =>
      ([leftSym c, stSym k.1, rightSym k.2], [stSym val.2.2, rightSym c, rightSym val.1])

/-- The string rewriting system associated with a machine `M`. -/
def machineRules (M : Machine) : List (List ℕ × List ℕ) :=
  M.flatMap fun e =>
    match List.lookup e.1 M with
    | none => []
    | some val => entryRules M.letters e.1 val

theorem mem_machineRules_iff {M : Machine} {l r : List ℕ} :
    (l, r) ∈ machineRules M ↔
      ∃ q a val, List.lookup (q, a) M = some val ∧ (l, r) ∈ entryRules M.letters (q, a) val := by
  simp only [machineRules, List.mem_flatMap]
  constructor
  · rintro ⟨⟨⟨q, a⟩, _⟩, _, hmem⟩
    rcases h : List.lookup (q, a) M with _ | val
    · simp [h] at hmem
    · simp only [h] at hmem
      exact ⟨q, a, val, h, hmem⟩
  · rintro ⟨q, a, val, hlook, hmem⟩
    refine ⟨((q, a), val), mem_of_lookup_eq_some hlook, ?_⟩
    simp [hlook, hmem]

theorem machineRules_length_eq (M : Machine) :
    ∀ p ∈ machineRules M, p.1.length = p.2.length := by
  rintro ⟨l, r⟩ hp
  obtain ⟨q, a, val, -, hmem⟩ := mem_machineRules_iff.1 hp
  dsimp only [entryRules] at hmem
  split_ifs at hmem
  · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    rfl
  · obtain ⟨c, -, hcr⟩ := List.mem_map.1 hmem
    simp only [Prod.mk.injEq] at hcr
    obtain ⟨rfl, rfl⟩ := hcr
    rfl

end System

section MortalBound

/-- Boundary class of a block in a decomposed word. -/
inductive BlockKind
  | inertL
  | inertR
  | active

/-- Either an inert non-state letter outside all ranges, or the maximal range around a state. -/
inductive Block
  | inert (s : ℕ) (h : ℕ)
  | active (u : HWord ℕ) (q : ℕ) (hq : ℕ) (w : HWord ℕ)

def Block.toWord : Block → HWord ℕ
  | .inert s h => [(s, h)]
  | .active u q hq w => u ++ [(stSym q, hq)] ++ w

def Block.kind : Block → BlockKind
  | .inert s _ => if s % 3 = 1 then .inertL else .inertR
  | .active _ _ _ _ => .active

def Block.WF : Block → Prop
  | .inert s _ => s % 3 = 1 ∨ s % 3 = 2
  | .active u _ _ w => (∀ z ∈ u, z.1 % 3 = 1) ∧ (∀ z ∈ w, z.1 % 3 = 2)

theorem Block.toWord_ne_nil (B : Block) : B.toWord ≠ [] := by
  cases B <;> simp [Block.toWord]

/-- Adjacency condition ensuring that every active block is maximal. -/
def AdjKind : BlockKind → BlockKind → Prop
  | .inertL, .active => False
  | .active, .inertR => False
  | _, _ => True

def ValidKinds : List BlockKind → Prop
  | [] => True
  | [_] => True
  | k₁ :: k₂ :: ks => AdjKind k₁ k₂ ∧ ValidKinds (k₂ :: ks)

theorem ValidKinds.not_active_inertR : ∀ {ks₁ ks₂ : List BlockKind},
    ValidKinds (ks₁ ++ .active :: .inertR :: ks₂) → False
  | [], _, h => h.1
  | [_], _, h => h.2.1
  | _ :: b :: ks₁, _, h => ValidKinds.not_active_inertR (ks₁ := b :: ks₁) h.2

theorem ValidKinds.not_inertL_active : ∀ {ks₁ ks₂ : List BlockKind},
    ValidKinds (ks₁ ++ .inertL :: .active :: ks₂) → False
  | [], _, h => h.1
  | [_], _, h => h.2.1
  | _ :: b :: ks₁, _, h => ValidKinds.not_inertL_active (ks₁ := b :: ks₁) h.2

theorem Block.kind_eq_inertR_of_head {B : Block} {z : ℕ × ℕ} {rest : HWord ℕ}
    (hwf : B.WF) (heq : B.toWord = z :: rest) (hz : z.1 % 3 = 2) : B.kind = .inertR := by
  cases B with
  | inert s h =>
    simp only [Block.toWord, List.cons.injEq] at heq
    obtain ⟨hs, _⟩ := heq
    have : s = z.1 := congrArg Prod.fst hs
    simp [Block.kind, this, hz]
  | active u q hq w =>
    cases u with
    | nil =>
      simp only [Block.toWord, List.nil_append, List.cons_append, List.cons.injEq] at heq
      have : stSym q = z.1 := congrArg Prod.fst heq.1
      rw [← this] at hz
      dsimp [stSym] at hz
      omega
    | cons z₀ u' =>
      simp only [Block.toWord, List.cons_append, List.cons.injEq] at heq
      have := hwf.1 z₀ List.mem_cons_self
      rw [heq.1] at this
      omega

theorem Block.kind_eq_inertL_of_last {B : Block} {z : ℕ × ℕ} {init : HWord ℕ}
    (hwf : B.WF) (heq : B.toWord = init ++ [z]) (hz : z.1 % 3 = 1) : B.kind = .inertL := by
  cases B with
  | inert s h =>
    have hlen := congrArg List.length heq
    simp only [Block.toWord, List.length_singleton, List.length_append] at hlen
    have hinit : init = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hinit
    simp only [Block.toWord, List.nil_append, List.cons.injEq] at heq
    have : s = z.1 := congrArg Prod.fst heq.1
    simp [Block.kind, this, hz]
  | active u q hq w =>
    rcases List.eq_nil_or_concat w with rfl | ⟨w', z₀, rfl⟩
    · simp only [Block.toWord, List.append_nil] at heq
      have := List.append_inj_right' heq rfl
      simp only [List.cons.injEq] at this
      have hst : stSym q = z.1 := congrArg Prod.fst this.1
      rw [← hst] at hz
      dsimp [stSym] at hz
      omega
    · rw [List.concat_eq_append] at heq hwf
      have h1 : u ++ [(stSym q, hq)] ++ (w' ++ [z₀]) = (u ++ [(stSym q, hq)] ++ w') ++ [z₀] := by
        simp [List.append_assoc]
      simp only [Block.toWord] at heq
      rw [h1] at heq
      have := List.append_inj_right' heq rfl
      simp only [List.cons.injEq] at this
      have hz0 := hwf.2 z₀ (by simp)
      rw [this.1] at hz0
      omega

theorem split_at_mid {α : Type*} {u w p₁ p₂ : List α} {m x : α} (P : α → Prop)
    (hu : ∀ z ∈ u, ¬ P z) (hw : ∀ z ∈ w, ¬ P z) (hx : P x)
    (heq : u ++ [m] ++ w = p₁ ++ x :: p₂) :
    p₁ = u ∧ x = m ∧ p₂ = w := by
  induction u generalizing p₁ with
  | nil =>
    cases p₁ with
    | nil =>
      simp only [List.nil_append, List.singleton_append, List.cons.injEq] at heq
      exact ⟨rfl, heq.1.symm, heq.2.symm⟩
    | cons a p₁' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      have hmem : x ∈ w := by rw [heq.2]; simp
      exact absurd hx (hw x hmem)
  | cons b u' ih =>
    cases p₁ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ hx) (hu b List.mem_cons_self)
    | cons a p₁' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, hrest⟩ := heq
      obtain ⟨rfl, rfl, rfl⟩ := ih (fun z hz => hu z (List.mem_cons_of_mem _ hz)) hrest
      exact ⟨rfl, rfl, rfl⟩

theorem Block.not_state_of_inert {s h : ℕ} (hwf : (Block.inert s h).WF) {z : ℕ × ℕ}
    (hz : z ∈ (Block.inert s h).toWord) : z.1 % 3 ≠ 0 := by
  simp only [Block.toWord, List.mem_singleton] at hz
  subst hz
  rcases hwf with h1 | h2 <;> omega

theorem locate_state_in_blocks : ∀ {bs : List Block} {pref suff : HWord ℕ} {q hq : ℕ},
    (∀ B ∈ bs, B.WF) →
    bs.flatMap Block.toWord = pref ++ (stSym q, hq) :: suff →
    ∃ bs₁ u w bs₂,
      bs = bs₁ ++ Block.active u q hq w :: bs₂ ∧
      pref = bs₁.flatMap Block.toWord ++ u ∧
      suff = w ++ bs₂.flatMap Block.toWord
  | [], _, _, _, _, _, heq => by simp at heq
  | B :: bs', pref, suff, q, hq, hwf, heq => by
    simp only [List.flatMap_cons] at heq
    obtain ⟨c_mid, h1, h2⟩ | ⟨a_mid, h1, h2⟩ := List.append_eq_append_iff.1 heq
    · obtain ⟨bs₁, u, w, bs₂, hbs, hc, hsuff⟩ :=
        locate_state_in_blocks (fun X hX => hwf X (List.mem_cons_of_mem _ hX)) h2
      exact ⟨B :: bs₁, u, w, bs₂, by rw [hbs]; rfl, by simp [h1, hc, List.append_assoc], hsuff⟩
    · cases a_mid with
      | nil =>
        rw [List.append_nil] at h1
        rw [List.nil_append] at h2
        have h2' : bs'.flatMap Block.toWord = ([] : HWord ℕ) ++ (stSym q, hq) :: suff := by
          simpa using h2.symm
        obtain ⟨bs₁, u, w, bs₂, hbs, hpref, hsuff⟩ :=
          locate_state_in_blocks (fun X hX => hwf X (List.mem_cons_of_mem _ hX)) h2'
        exact ⟨B :: bs₁, u, w, bs₂, by rw [hbs]; rfl, by simp [← h1, ← hpref], hsuff⟩
      | cons z₀ b_suff =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨hz0, hsuff⟩ := h2
        rw [← hz0] at h1
        have hBwf := hwf B List.mem_cons_self
        cases B with
        | inert s h =>
          have hmem : (stSym q, hq) ∈ (Block.inert s h).toWord := by rw [h1]; simp
          have := Block.not_state_of_inert hBwf hmem
          dsimp [stSym] at this
          omega
        | active u q' hq' w =>
          simp only [Block.toWord] at h1
          obtain ⟨hpu, hm, hbw⟩ := split_at_mid (fun p : ℕ × ℕ => p.1 % 3 = 0)
            (fun z hz => by have := hBwf.1 z hz; omega)
            (fun z hz => by have := hBwf.2 z hz; omega)
            (by dsimp [stSym]; omega) h1
          simp only [Prod.mk.injEq, stSym] at hm
          have hqq : q = q' := by omega
          have hhqq : hq = hq' := hm.2
          exact ⟨[], u, w, bs', by simp [hqq, hhqq], by simp [hpu], by rw [hsuff, hbw]⟩

/-- Zero-padded lookup in a list of tape letters. -/
def nthZero : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, i + 1 => nthZero as i

theorem nthZero_append_cons (U W : List ℕ) (a : ℕ) :
    nthZero (U ++ a :: W) U.length = a := by
  induction U with
  | nil => rfl
  | cons _ U ih => exact ih

theorem nthZero_append_cons_congr (U W : List ℕ) (a b : ℕ) {i : ℕ} (hi : i ≠ U.length) :
    nthZero (U ++ a :: W) i = nthZero (U ++ b :: W) i := by
  induction U generalizing i with
  | nil =>
    cases i with
    | zero => exact absurd rfl hi
    | succ j => rfl
  | cons _ U ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (fun h => hi (congrArg Nat.succ h))

/-- Machine configuration encoded by an active block `(u, q, w)`. -/
def blockConfig (u : HWord ℕ) (q : ℕ) (w : HWord ℕ) : Config :=
  let T := (u.map fun z => z.1 / 3) ++ (w.map fun z => z.1 / 3)
  ⟨q, fun z => if 0 ≤ z then nthZero T z.toNat else 0, (u.length : ℤ)⟩

theorem next_blockConfig_right {M : Machine} {q a b p h₁ h' : ℕ} {u w' : HWord ℕ}
    (hlook : List.lookup (q, a) M = some (b, true, p)) :
    M.next (blockConfig u q ((rightSym a, h₁) :: w')) =
      some (blockConfig (u ++ [(leftSym b, h')]) p w') := by
  let U := u.map fun z => z.1 / 3
  let W := w'.map fun z => z.1 / 3
  have hUlen : u.length = U.length := (List.length_map _).symm
  have hlen : (u.length : ℤ).toNat = U.length := by simp [hUlen]
  have ha : rightSym a / 3 = a := by dsimp [rightSym]; omega
  have hb : leftSym b / 3 = b := by dsimp [leftSym]; omega
  have hpos_nonneg : (0 : ℤ) ≤ (u.length : ℤ) := Int.natCast_nonneg _
  have hread : (blockConfig u q ((rightSym a, h₁) :: w')).tape (u.length : ℤ) = a := by
    dsimp [blockConfig]
    rw [ha, hUlen]
    exact nthZero_append_cons U W a
  simp only [Machine.next]
  change (List.lookup (q, (blockConfig u q ((rightSym a, h₁) :: w')).tape (u.length : ℤ)) M).map _ = _
  rw [hread, hlook]
  simp only [Option.map_some, Option.some.injEq]
  dsimp only [blockConfig]
  simp only [Config.mk.injEq, List.map_append, List.map_cons, List.map_nil, hb, List.append_assoc,
    List.singleton_append, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
    ↓reduceIte, true_and, and_true]
  funext z
  by_cases hz : z = (u.length : ℤ)
  · subst hz
    rw [Function.update_self, if_pos hpos_nonneg, hlen]
    exact (nthZero_append_cons U W b).symm
  · rw [Function.update_of_ne hz]
    by_cases h0 : (0 : ℤ) ≤ z
    · rw [if_pos h0, if_pos h0, ha]
      have hne : z.toNat ≠ U.length := by omega
      exact nthZero_append_cons_congr U W a b hne
    · rw [if_neg h0, if_neg h0]

theorem next_blockConfig_left {M : Machine} {q a b c p h₀ h₂ h' : ℕ} {u' w' : HWord ℕ}
    (hlook : List.lookup (q, a) M = some (b, false, p)) :
    M.next (blockConfig (u' ++ [(leftSym c, h₀)]) q ((rightSym a, h₂) :: w')) =
      some (blockConfig u' p ((rightSym c, h') :: (rightSym b, h') :: w')) := by
  let U' := u'.map fun z => z.1 / 3
  let W' := w'.map fun z => z.1 / 3
  have ha : rightSym a / 3 = a := by dsimp [rightSym]; omega
  have hb : rightSym b / 3 = b := by dsimp [rightSym]; omega
  have hcL : leftSym c / 3 = c := by dsimp [leftSym]; omega
  have hcR : rightSym c / 3 = c := by dsimp [rightSym]; omega
  have hpos : ((u' ++ [(leftSym c, h₀)]).length : ℤ) = ((u'.length + 1 : ℕ) : ℤ) := by simp
  have hpos_nonneg : (0 : ℤ) ≤ ((u'.length + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
  have hlen : ((u'.length + 1 : ℕ) : ℤ).toNat = (U' ++ [c]).length := by simp [U']
  have hT1 : ((u' ++ [(leftSym c, h₀)]).map fun z => z.1 / 3) ++
      (((rightSym a, h₂) :: w').map fun z => z.1 / 3) = (U' ++ [c]) ++ a :: W' := by
    simp [U', W', hcL, ha]
  have hT2 : (u'.map fun z => z.1 / 3) ++
      (((rightSym c, h') :: (rightSym b, h') :: w').map fun z => z.1 / 3) = (U' ++ [c]) ++ b :: W' := by
    simp [U', W', hcR, hb, List.append_assoc]
  have hread : (blockConfig (u' ++ [(leftSym c, h₀)]) q ((rightSym a, h₂) :: w')).tape
      ((u' ++ [(leftSym c, h₀)]).length : ℤ) = a := by
    dsimp only [blockConfig]
    rw [hT1, hpos, if_pos hpos_nonneg, hlen]
    exact nthZero_append_cons (U' ++ [c]) W' a
  simp only [Machine.next]
  change (List.lookup (q, (blockConfig (u' ++ [(leftSym c, h₀)]) q ((rightSym a, h₂) :: w')).tape
    ((u' ++ [(leftSym c, h₀)]).length : ℤ)) M).map _ = _
  rw [hread, hlook]
  simp only [Option.map_some, Option.some.injEq]
  dsimp only [blockConfig]
  simp only [Config.mk.injEq, Bool.false_eq_true, ↓reduceIte, true_and]
  refine ⟨?_, by push_cast [hpos]; ring⟩
  rw [hT1, hT2, hpos]
  funext z
  by_cases hz : z = ((u'.length + 1 : ℕ) : ℤ)
  · subst hz
    rw [Function.update_self, if_pos hpos_nonneg, hlen]
    exact (nthZero_append_cons (U' ++ [c]) W' b).symm
  · rw [Function.update_of_ne hz]
    by_cases h0 : (0 : ℤ) ≤ z
    · rw [if_pos h0, if_pos h0]
      have hne : z.toNat ≠ (U' ++ [c]).length := by
        have : (U' ++ [c]).length = u'.length + 1 := by simp [U']
        omega
      exact nthZero_append_cons_congr (U' ++ [c]) W' a b hne
    · rw [if_neg h0, if_neg h0]

/-- History invariant of one block in a reachable word. -/
def Block.Valid (M : Machine) : Block → Prop
  | .inert s h => (s % 3 = 1 ∨ s % 3 = 2) ∧ h = 0
  | .active u q hq w =>
      ((∀ z ∈ u, z.1 % 3 = 1) ∧ (∀ z ∈ w, z.1 % 3 = 2)) ∧
      ∃ (k : ℕ) (C : ℕ → Config),
        C k = blockConfig u q w ∧
        (∀ i < k, M.next (C i) = some (C (i + 1))) ∧
        ∀ z ∈ u ++ [(stSym q, hq)] ++ w, z.2 ≤ k

theorem Block.Valid.wf {M : Machine} {B : Block} (h : B.Valid M) : B.WF := by
  cases B with
  | inert _ _ => exact h.1
  | active _ _ _ _ => exact h.1

def Block.Zero (B : Block) : Prop :=
  B.WF ∧ ∀ z ∈ B.toWord, z.2 = 0

theorem Block.Zero.valid (M : Machine) {B : Block} (h : B.Zero) : B.Valid M := by
  cases B with
  | inert s h0 =>
    have hz := h.2 (s, h0) (by simp [Block.toWord])
    exact ⟨h.1, hz⟩
  | active u q hq w =>
    refine ⟨h.1, 0, fun _ => blockConfig u q w, rfl, by intro i hi; omega, ?_⟩
    intro z hz
    have := h.2 z hz
    omega

/-- Collects leading right-side inert letters so a newly prepended state absorbs its right range. -/
def takeRightInert : List Block → HWord ℕ × List Block
  | .inert s h :: bs =>
    if s % 3 = 2 then
      let res := takeRightInert bs
      ((s, h) :: res.1, res.2)
    else
      ([], .inert s h :: bs)
  | bs => ([], bs)

theorem ValidKinds.tail : ∀ {k : BlockKind} {ks : List BlockKind},
    ValidKinds (k :: ks) → ValidKinds ks
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, _ :: _ :: _, h => h.2

theorem takeRightInert_spec : ∀ (bs : List Block),
    (∀ B ∈ bs, B.Zero) →
    ValidKinds (bs.map Block.kind) →
    (takeRightInert bs).1 ++ (takeRightInert bs).2.flatMap Block.toWord = bs.flatMap Block.toWord ∧
    (∀ z ∈ (takeRightInert bs).1, z.1 % 3 = 2 ∧ z.2 = 0) ∧
    (∀ B ∈ (takeRightInert bs).2, B.Zero) ∧
    ValidKinds (.active :: (takeRightInert bs).2.map Block.kind)
  | [], _, _ => ⟨rfl, by simp [takeRightInert], by simp [takeRightInert], trivial⟩
  | .active u q hq w :: bs, hval, hvk => ⟨rfl, by simp [takeRightInert], hval, ⟨trivial, hvk⟩⟩
  | .inert s h :: bs, hval, hvk => by
    have hs := hval (.inert s h) List.mem_cons_self
    have hh0 : h = 0 := hs.2 (s, h) (by simp [Block.toWord])
    by_cases h2 : s % 3 = 2
    · simp only [takeRightInert, h2, ↓reduceIte]
      obtain ⟨hword, hrw, hrest, hvk'⟩ :=
        takeRightInert_spec bs (fun B hB => hval B (List.mem_cons_of_mem _ hB)) hvk.tail
      refine ⟨?_, ?_, hrest, hvk'⟩
      · simp [Block.toWord, ← hword]
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz'
        · exact ⟨h2, hh0⟩
        · exact hrw z hz'
    · simp only [takeRightInert, h2, ↓reduceIte, List.nil_append]
      have h1 : s % 3 = 1 := by rcases hs.1 with h1 | h2' <;> omega
      have hkind : (Block.inert s h).kind = .inertL := by simp [Block.kind, h1]
      refine ⟨trivial, by simp, hval, ?_⟩
      change AdjKind .active (Block.inert s h).kind ∧ ValidKinds ((Block.inert s h :: bs).map Block.kind)
      rw [hkind]
      exact ⟨trivial, hvk⟩

/-- Prepends one start symbol with height zero to a valid block decomposition. -/
def consStartSym (s : ℕ) (bs : List Block) : List Block :=
  if s % 3 = 0 then
    let res := takeRightInert bs
    .active [] (s / 3) 0 res.1 :: res.2
  else if s % 3 = 1 then
    match bs with
    | .active u q hq w :: bs' => .active ((s, 0) :: u) q hq w :: bs'
    | _ => .inert s 0 :: bs
  else
    .inert s 0 :: bs

theorem consStartSym_spec (s : ℕ) (bs : List Block)
    (hval : ∀ B ∈ bs, B.Zero) (hvk : ValidKinds (bs.map Block.kind)) :
    (consStartSym s bs).flatMap Block.toWord = (s, 0) :: bs.flatMap Block.toWord ∧
    (∀ B ∈ consStartSym s bs, B.Zero) ∧
    ValidKinds ((consStartSym s bs).map Block.kind) := by
  unfold consStartSym
  by_cases h0 : s % 3 = 0
  · rw [if_pos h0]
    obtain ⟨hword, hrw, hrest, hvk'⟩ := takeRightInert_spec bs hval hvk
    have hst : stSym (s / 3) = s := by dsimp [stSym]; omega
    refine ⟨by simp [Block.toWord, hst, ← hword], ?_, hvk'⟩
    intro B hB
    rcases List.mem_cons.1 hB with rfl | hB'
    · refine ⟨⟨by simp, fun z hz => (hrw z hz).1⟩, ?_⟩
      intro z hz
      simp only [Block.toWord, List.nil_append, List.singleton_append, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · rfl
      · exact (hrw z hz').2
    · exact hrest B hB'
  · by_cases h1 : s % 3 = 1
    · rw [if_neg h0, if_pos h1]
      rcases bs with _ | ⟨B, bs'⟩
      · refine ⟨rfl, ?_, trivial⟩
        intro B hB
        rcases List.mem_cons.1 hB with rfl | hB'
        · exact ⟨Or.inl h1, by simp [Block.toWord]⟩
        · simp at hB'
      · cases B with
        | active u q hq w =>
          have hB := hval (.active u q hq w) List.mem_cons_self
          refine ⟨by simp [Block.toWord], ?_, hvk⟩
          intro X hX
          rcases List.mem_cons.1 hX with rfl | hX'
          · refine ⟨⟨?_, hB.1.2⟩, ?_⟩
            · intro z hz
              rcases List.mem_cons.1 hz with rfl | hz'
              · exact h1
              · exact hB.1.1 z hz'
            · intro z hz
              simp only [Block.toWord, List.cons_append, List.mem_cons] at hz
              rcases hz with rfl | hz'
              · rfl
              · exact hB.2 z hz'
          · exact hval X (List.mem_cons_of_mem _ hX')
        | inert s' h' =>
          have hkind : (Block.inert s 0).kind = .inertL := by simp [Block.kind, h1]
          refine ⟨rfl, ?_, ?_⟩
          · intro X hX
            rcases List.mem_cons.1 hX with rfl | hX'
            · exact ⟨Or.inl h1, by simp [Block.toWord]⟩
            · exact hval X hX'
          · change AdjKind (Block.inert s 0).kind (Block.inert s' h').kind ∧
              ValidKinds ((Block.inert s' h' :: bs').map Block.kind)
            rw [hkind]
            dsimp only [Block.kind]
            split_ifs <;> exact ⟨trivial, hvk⟩
    · have h2 : s % 3 = 2 := by omega
      rw [if_neg h0, if_neg h1]
      refine ⟨rfl, ?_, ?_⟩
      · intro X hX
        rcases List.mem_cons.1 hX with rfl | hX'
        · exact ⟨Or.inr h2, by simp [Block.toWord]⟩
        · exact hval X hX'
      · rcases bs with _ | ⟨B, bs'⟩
        · trivial
        · have hkind : (Block.inert s 0).kind = .inertR := by simp [Block.kind, h1]
          change AdjKind (Block.inert s 0).kind B.kind ∧ ValidKinds ((B :: bs').map Block.kind)
          rw [hkind]
          cases B.kind <;> exact ⟨trivial, hvk⟩

/-- Decomposes a start word into maximal active blocks and inert letters. -/
def parseStart (w : List ℕ) : List Block :=
  w.foldr consStartSym []

theorem parseStart_spec (M : Machine) (w : List ℕ) :
    (parseStart w).flatMap Block.toWord = start w ∧
    (∀ B ∈ parseStart w, B.Valid M) ∧
    ValidKinds ((parseStart w).map Block.kind) := by
  suffices h : (parseStart w).flatMap Block.toWord = start w ∧
      (∀ B ∈ parseStart w, B.Zero) ∧
      ValidKinds ((parseStart w).map Block.kind) by
    exact ⟨h.1, fun B hB => (h.2.1 B hB).valid M, h.2.2⟩
  induction w with
  | nil => exact ⟨rfl, by simp [parseStart], trivial⟩
  | cons s w ih =>
    obtain ⟨hw, hz, hvk⟩ := ih
    obtain ⟨hw', hz', hvk'⟩ := consStartSym_spec s (parseStart w) hz hvk
    refine ⟨?_, hz', hvk'⟩
    dsimp only [parseStart, List.foldr_cons, start, List.map_cons]
    change (consStartSym s (parseStart w)).flatMap Block.toWord = (s, 0) :: start w
    rw [hw', hw]

theorem not_head_rightSym_after_active {M : Machine} {bs₁ bs₂ : List Block}
    {u : HWord ℕ} {q hq a h₁ : ℕ} {y : HWord ℕ}
    (hval : ∀ B ∈ bs₁ ++ Block.active u q hq [] :: bs₂, B.Valid M)
    (hvk : ValidKinds ((bs₁ ++ Block.active u q hq [] :: bs₂).map Block.kind))
    (heq : (rightSym a, h₁) :: y = bs₂.flatMap Block.toWord) : False := by
  cases bs₂ with
  | nil => simp at heq
  | cons B₂ bs₂' =>
    simp only [List.flatMap_cons] at heq
    rcases hb2 : B₂.toWord with _ | ⟨z₂, rest₂⟩
    · exact Block.toWord_ne_nil B₂ hb2
    · rw [hb2, List.cons_append] at heq
      simp only [List.cons.injEq] at heq
      have hB2wf : B₂.WF := (hval B₂ (by simp)).wf
      have hk2 : B₂.kind = .inertR :=
        Block.kind_eq_inertR_of_head hB2wf hb2 (by rw [← heq.1]; dsimp [rightSym]; omega)
      have hmap : (bs₁ ++ Block.active u q hq [] :: B₂ :: bs₂').map Block.kind =
          bs₁.map Block.kind ++ .active :: .inertR :: bs₂'.map Block.kind := by
        simp only [List.map_append, List.map_cons, hk2]
        rfl
      rw [hmap] at hvk
      exact ValidKinds.not_active_inertR hvk

theorem not_last_leftSym_before_active {M : Machine} {bs₁ bs₂ : List Block}
    {w : HWord ℕ} {q hq c h₀ : ℕ} {x : HWord ℕ}
    (hval : ∀ B ∈ bs₁ ++ Block.active [] q hq w :: bs₂, B.Valid M)
    (hvk : ValidKinds ((bs₁ ++ Block.active [] q hq w :: bs₂).map Block.kind))
    (heq : x ++ [(leftSym c, h₀)] = bs₁.flatMap Block.toWord) : False := by
  rcases List.eq_nil_or_concat bs₁ with rfl | ⟨bs₁', B₁, rfl⟩
  · have := congrArg List.length heq
    simp at this
  · rw [List.concat_eq_append] at heq hval hvk
    rw [List.flatMap_append, List.flatMap_singleton] at heq
    rcases List.eq_nil_or_concat B₁.toWord with hb1 | ⟨init₁, z₁, hb1⟩
    · exact Block.toWord_ne_nil B₁ hb1
    · rw [List.concat_eq_append] at hb1
      rw [hb1, ← List.append_assoc] at heq
      have hz1 := List.append_inj_right' heq rfl
      simp only [List.cons.injEq, and_true] at hz1
      have hB1wf : B₁.WF := (hval B₁ (by simp)).wf
      have hk1 : B₁.kind = .inertL :=
        Block.kind_eq_inertL_of_last hB1wf hb1 (by rw [← hz1]; dsimp [leftSym]; omega)
      have hmap : ((bs₁' ++ [B₁]) ++ Block.active [] q hq w :: bs₂).map Block.kind =
          bs₁'.map Block.kind ++ .inertL :: .active :: bs₂.map Block.kind := by
        simp only [List.append_assoc, List.singleton_append, List.map_append, List.map_cons, hk1]
        rfl
      rw [hmap] at hvk
      exact ValidKinds.not_inertL_active hvk

theorem step_blocks {M : Machine} {bs : List Block} {v' : HWord ℕ}
    (hval : ∀ B ∈ bs, B.Valid M) (hvk : ValidKinds (bs.map Block.kind))
    (hst : TStep (listSystem (machineRules M)) (bs.flatMap Block.toWord) v') :
    ∃ bs' : List Block,
      v' = bs'.flatMap Block.toWord ∧
      (∀ B ∈ bs', B.Valid M) ∧
      ValidKinds (bs'.map Block.kind) := by
  generalize hv : bs.flatMap Block.toWord = v at hst
  obtain ⟨rule, x, a₀, h₀, u₀, y, letters⟩ := hst
  rename_i l r
  obtain ⟨q, a, ⟨b, dir, p⟩, hlook, hmem⟩ := mem_machineRules_iff.1 rule
  rcases dir with _ | _
  · dsimp only [entryRules] at hmem
    rw [if_neg Bool.false_ne_true] at hmem
    obtain ⟨c, -, hcr⟩ := List.mem_map.1 hmem
    simp only [Prod.mk.injEq] at hcr
    obtain ⟨rfl, rfl⟩ := hcr
    obtain ⟨h₁, h₂, rfl, rfl⟩ : ∃ h₁ h₂, a₀ = leftSym c ∧ u₀ = [(stSym q, h₁), (rightSym a, h₂)] := by
      match u₀, letters with
      | [(c₁, h₁), (c₂, h₂)], hlet =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hlet
        exact ⟨h₁, h₂, hlet.1, by rw [hlet.2.1, hlet.2.2]⟩
    have hv' : bs.flatMap Block.toWord = (x ++ [(leftSym c, h₀)]) ++ (stSym q, h₁) :: (rightSym a, h₂) :: y := by
      simpa [List.append_assoc] using hv
    obtain ⟨bs₁, u, w, bs₂, rfl, hx, hy⟩ :=
      locate_state_in_blocks (fun B hB => (hval B hB).wf) hv'
    rcases w with _ | ⟨zw, w'⟩
    · exact False.elim (not_head_rightSym_after_active hval hvk hy)
    · simp only [List.cons_append, List.cons.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      rcases List.eq_nil_or_concat u with rfl | ⟨u', zu, rfl⟩
      · simp only [List.append_nil] at hx
        exact False.elim (not_last_leftSym_before_active hval hvk hx)
      · rw [List.concat_eq_append] at hx hval hvk
        rw [← List.append_assoc] at hx
        have hzu := List.append_inj_right' hx rfl
        have hxeq := List.append_inj_left' hx rfl
        simp only [List.cons.injEq, and_true] at hzu
        subst hzu
        subst hxeq
        let B' := Block.active u' p (h₀ + 1) ((rightSym c, h₀ + 1) :: (rightSym b, h₀ + 1) :: w')
        refine ⟨bs₁ ++ B' :: bs₂, ?_, ?_, ?_⟩
        · simp [B', Block.toWord, List.append_assoc]
        · intro B hB
          simp only [List.mem_append, List.mem_cons] at hB
          rcases hB with hB1 | rfl | hB2
          · exact hval B (by simp [hB1])
          · obtain ⟨⟨hu, hw⟩, k, C, hCk, hCstep, hCh⟩ :=
              hval (Block.active (u' ++ [(leftSym c, h₀)]) q h₁ ((rightSym a, h₂) :: w')) (by simp)
            refine ⟨⟨fun z hz => hu z (by simp [hz]), ?_⟩,
              k + 1, fun i => if i = k + 1 then blockConfig u' p ((rightSym c, h₀ + 1) :: (rightSym b, h₀ + 1) :: w') else C i,
              by simp, ?_, ?_⟩
            · intro z hz
              simp only [List.mem_cons] at hz
              rcases hz with rfl | rfl | hz'
              · dsimp [rightSym]; omega
              · dsimp [rightSym]; omega
              · exact hw z (List.mem_cons_of_mem _ hz')
            · intro i hi
              dsimp only
              by_cases hik : i = k
              · have hkne : i ≠ k + 1 := by omega
                have hik1 : i + 1 = k + 1 := by omega
                rw [if_neg hkne, if_pos hik1, hik, hCk]
                exact next_blockConfig_left hlook
              · have h1 : i ≠ k + 1 := by omega
                have h2 : i + 1 ≠ k + 1 := by omega
                rw [if_neg h1, if_neg h2]
                exact hCstep i (by omega)
            · have hh0 : h₀ ≤ k := hCh (leftSym c, h₀) (by simp)
              intro z hz
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with ((hz1 | rfl) | (rfl | rfl | hz2))
              · exact le_trans (hCh z (by simp [hz1])) (Nat.le_succ k)
              · omega
              · omega
              · omega
              · exact le_trans (hCh z (by simp [hz2])) (Nat.le_succ k)
          · exact hval B (by simp [hB2])
        · have hmap : (bs₁ ++ B' :: bs₂).map Block.kind =
              (bs₁ ++ Block.active (u' ++ [(leftSym c, h₀)]) q h₁ ((rightSym a, h₂) :: w') :: bs₂).map Block.kind := by
            simp [B', Block.kind]
          rwa [hmap]
  · dsimp only [entryRules] at hmem
    rw [if_pos rfl, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    obtain ⟨h₁, rfl, rfl⟩ : ∃ h₁, a₀ = stSym q ∧ u₀ = [(rightSym a, h₁)] := by
      match u₀, letters with
      | [(c₁, h₁)], hlet =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hlet
        exact ⟨h₁, hlet.1, by rw [hlet.2]⟩
    have hv' : bs.flatMap Block.toWord = x ++ (stSym q, h₀) :: (rightSym a, h₁) :: y := by
      simpa [List.append_assoc] using hv
    obtain ⟨bs₁, u, w, bs₂, rfl, rfl, hy⟩ :=
      locate_state_in_blocks (fun B hB => (hval B hB).wf) hv'
    rcases w with _ | ⟨zw, w'⟩
    · exact False.elim (not_head_rightSym_after_active hval hvk hy)
    · simp only [List.cons_append, List.cons.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      let B' := Block.active (u ++ [(leftSym b, h₀ + 1)]) p (h₀ + 1) w'
      refine ⟨bs₁ ++ B' :: bs₂, ?_, ?_, ?_⟩
      · simp [B', Block.toWord, List.append_assoc]
      · intro B hB
        simp only [List.mem_append, List.mem_cons] at hB
        rcases hB with hB1 | rfl | hB2
        · exact hval B (by simp [hB1])
        · obtain ⟨⟨hu, hw⟩, k, C, hCk, hCstep, hCh⟩ :=
            hval (Block.active u q h₀ ((rightSym a, h₁) :: w')) (by simp)
          refine ⟨⟨?_, fun z hz => hw z (List.mem_cons_of_mem _ hz)⟩,
            k + 1, fun i => if i = k + 1 then blockConfig (u ++ [(leftSym b, h₀ + 1)]) p w' else C i,
            by simp, ?_, ?_⟩
          · intro z hz
            simp only [List.mem_append, List.mem_singleton] at hz
            rcases hz with hz' | rfl
            · exact hu z hz'
            · dsimp [leftSym]; omega
          · intro i hi
            dsimp only
            by_cases hik : i = k
            · have hkne : i ≠ k + 1 := by omega
              have hik1 : i + 1 = k + 1 := by omega
              rw [if_neg hkne, if_pos hik1, hik, hCk]
              exact next_blockConfig_right hlook
            · have h1 : i ≠ k + 1 := by omega
              have h2 : i + 1 ≠ k + 1 := by omega
              rw [if_neg h1, if_neg h2]
              exact hCstep i (by omega)
          · have hh0 : h₀ ≤ k := hCh (stSym q, h₀) (by simp)
            intro z hz
            simp only [List.mem_append, List.mem_singleton] at hz
            rcases hz with ((hz1 | rfl) | rfl) | hz2
            · exact le_trans (hCh z (by simp [hz1])) (Nat.le_succ k)
            · omega
            · omega
            · exact le_trans (hCh z (by simp [hz2])) (Nat.le_succ k)
        · exact hval B (by simp [hB2])
      · have hmap : (bs₁ ++ B' :: bs₂).map Block.kind =
            (bs₁ ++ Block.active u q h₀ ((rightSym a, h₁) :: w') :: bs₂).map Block.kind := by
          simp [B', Block.kind]
        rwa [hmap]

/-- If `M` is mortal, one number bounds all run lengths of `M` and all reachable top heights of its system. -/
theorem topBoundedBy_of_mortal {M : Machine} (hM : M.Mortal) :
    ∃ N, (∀ (n : ℕ) (C : ℕ → Config), (∀ k < n, M.next (C k) = some (C (k + 1))) → n ≤ N) ∧
      TopBoundedBy (listSystem (machineRules M)) N := by
  obtain ⟨N, hN⟩ := hM.exists_run_bound
  refine ⟨N, hN, fun w v hv => ?_⟩
  have hreach : ∃ bs : List Block,
      v = bs.flatMap Block.toWord ∧
      (∀ B ∈ bs, B.Valid M) ∧
      ValidKinds (bs.map Block.kind) := by
    induction hv with
    | refl =>
      obtain ⟨h1, h2, h3⟩ := parseStart_spec M w
      exact ⟨parseStart w, h1.symm, h2, h3⟩
    | tail _ st ih =>
      obtain ⟨bs, rfl, hval, hvk⟩ := ih
      exact step_blocks hval hvk st
  obtain ⟨bs, rfl, hval, -⟩ := hreach
  intro z hz
  obtain ⟨B, hB, hzB⟩ := List.mem_flatMap.1 hz
  have hBv := hval B hB
  cases B with
  | inert s h =>
    simp only [Block.toWord, List.mem_singleton] at hzB
    subst hzB
    rw [hBv.2]
    exact Nat.zero_le N
  | active u q hq w =>
    obtain ⟨_, k, C, -, hCstep, hCh⟩ := hBv
    exact le_trans (hCh z hzB) (hN k C hCstep)

theorem topBounded_of_mortal {M : Machine} (hM : M.Mortal) :
    TopBounded (listSystem (machineRules M)) := by
  obtain ⟨N, -, htop⟩ := topBoundedBy_of_mortal hM
  exact ⟨N, htop⟩

end MortalBound

section Mirror

/-- Disjoint union of a machine `M` on even states and its mirror image on odd states. -/
def mirrorUnion (M : Machine) : Machine :=
  M.flatMap fun e =>
    [((2 * e.1.1, e.1.2), (e.2.1, e.2.2.1, 2 * e.2.2.2)),
     ((2 * e.1.1 + 1, e.1.2), (e.2.1, !e.2.2.1, 2 * e.2.2.2 + 1))]

theorem lookup_mirrorUnion_even (M : Machine) (q a : ℕ) :
    List.lookup (2 * q, a) (mirrorUnion M) =
      (List.lookup (q, a) M).map fun v => (v.1, v.2.1, 2 * v.2.2) := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    rcases e with ⟨⟨q', a'⟩, b, dir, p⟩
    have hodd : ((2 * q, a) == (2 * q' + 1, a')) = false :=
      beq_false_of_ne (fun h => by have := congrArg Prod.fst h; omega)
    change List.lookup (2 * q, a)
      (((2 * q', a'), (b, dir, 2 * p)) :: ((2 * q' + 1, a'), (b, !dir, 2 * p + 1)) :: mirrorUnion M) = _
    by_cases hqa : (q, a) = (q', a')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqa
      simp [List.lookup]
    · have heven : ((2 * q, a) == (2 * q', a')) = false :=
        beq_false_of_ne (fun h => hqa (Prod.ext (by have := congrArg Prod.fst h; omega)
          (by simpa using congrArg Prod.snd h)))
      have horig : ((q, a) == (q', a')) = false := beq_false_of_ne hqa
      simp [List.lookup, heven, hodd, horig, ih]

theorem lookup_mirrorUnion_odd (M : Machine) (q a : ℕ) :
    List.lookup (2 * q + 1, a) (mirrorUnion M) =
      (List.lookup (q, a) M).map fun v => (v.1, !v.2.1, 2 * v.2.2 + 1) := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    rcases e with ⟨⟨q', a'⟩, b, dir, p⟩
    have heven : ((2 * q + 1, a) == (2 * q', a')) = false :=
      beq_false_of_ne (fun h => by have := congrArg Prod.fst h; omega)
    change List.lookup (2 * q + 1, a)
      (((2 * q', a'), (b, dir, 2 * p)) :: ((2 * q' + 1, a'), (b, !dir, 2 * p + 1)) :: mirrorUnion M) = _
    by_cases hqa : (q, a) = (q', a')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqa
      simp [List.lookup, heven]
    · have hodd : ((2 * q + 1, a) == (2 * q' + 1, a')) = false :=
        beq_false_of_ne (fun h => hqa (Prod.ext (by have := congrArg Prod.fst h; omega)
          (by simpa using congrArg Prod.snd h)))
      have horig : ((q, a) == (q', a')) = false := beq_false_of_ne hqa
      simp [List.lookup, heven, hodd, horig, ih]

/-- Embedding of a configuration into the even-state copy. -/
def evenConfig (C : Config) : Config :=
  ⟨2 * C.state, C.tape, C.pos⟩

/-- Embedding of a configuration into the mirrored odd-state copy. -/
def oddConfig (C : Config) : Config :=
  ⟨2 * C.state + 1, fun z => C.tape (-z), -C.pos⟩

theorem evenConfig_injective : Function.Injective evenConfig := by
  rintro ⟨q₁, t₁, p₁⟩ ⟨q₂, t₂, p₂⟩ h
  simp only [evenConfig, Config.mk.injEq] at h
  obtain ⟨hq, rfl, rfl⟩ := h
  have : q₁ = q₂ := by omega
  subst this
  rfl

theorem oddConfig_injective : Function.Injective oddConfig := by
  rintro ⟨q₁, t₁, p₁⟩ ⟨q₂, t₂, p₂⟩ h
  simp only [oddConfig, Config.mk.injEq] at h
  obtain ⟨hq, ht, hp⟩ := h
  have hq' : q₁ = q₂ := by omega
  have hp' : p₁ = p₂ := by omega
  have ht' : t₁ = t₂ := by
    funext z
    have := congrFun ht (-z)
    simpa only [neg_neg] using this
  subst hq' hp' ht'
  rfl

theorem next_evenConfig (M : Machine) (C : Config) :
    (mirrorUnion M).next (evenConfig C) = (M.next C).map evenConfig := by
  simp only [Machine.next, evenConfig, lookup_mirrorUnion_even, Option.map_map]
  rfl

theorem next_oddConfig (M : Machine) (C : Config) :
    (mirrorUnion M).next (oddConfig C) = (M.next C).map oddConfig := by
  simp only [Machine.next, oddConfig, neg_neg, lookup_mirrorUnion_odd, Option.map_map]
  rcases List.lookup (C.state, C.tape C.pos) M with _ | ⟨b, dir, p⟩
  · rfl
  · simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
    dsimp only [oddConfig]
    simp only [Config.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · funext z
      by_cases hz : z = -C.pos
      · rw [hz, Function.update_self, neg_neg, Function.update_self]
      · have hnz : -z ≠ C.pos := by omega
        rw [Function.update_of_ne hz, Function.update_of_ne hnz]
    · cases dir <;> simp <;> ring

theorem mirrorUnion_step_parity {M : Machine} {C C' : Config}
    (h : (mirrorUnion M).next C = some C') : C'.state % 2 = C.state % 2 := by
  by_cases he : C.state % 2 = 0
  · have hq : C.state = 2 * (C.state / 2) := by omega
    dsimp only [Machine.next] at h
    rw [hq, lookup_mirrorUnion_even] at h
    rcases hl : List.lookup (C.state / 2, C.tape C.pos) M with _ | v
    · rw [hl] at h; simp at h
    · rw [hl] at h
      simp only [Option.map_some, Option.some.injEq] at h
      rw [← h]
      dsimp only
      omega
  · have hq : C.state = 2 * (C.state / 2) + 1 := by omega
    dsimp only [Machine.next] at h
    rw [hq, lookup_mirrorUnion_odd] at h
    rcases hl : List.lookup (C.state / 2, C.tape C.pos) M with _ | v
    · rw [hl] at h; simp at h
    · rw [hl] at h
      simp only [Option.map_some, Option.some.injEq] at h
      rw [← h]
      dsimp only
      omega

theorem mirrorUnion_mortal_iff (M : Machine) : (mirrorUnion M).Mortal ↔ M.Mortal := by
  constructor
  · intro hM' ⟨C, hC⟩
    refine hM' ⟨fun n => evenConfig (C n), fun n => ?_⟩
    rw [next_evenConfig, hC n]
    rfl
  · intro hM ⟨D, hD⟩
    have hpar : ∀ n, (D n).state % 2 = (D 0).state % 2 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [mirrorUnion_step_parity (hD n), ih]
    by_cases h0 : (D 0).state % 2 = 0
    · let C : ℕ → Config := fun n => ⟨(D n).state / 2, (D n).tape, (D n).pos⟩
      have hev : ∀ n, evenConfig (C n) = D n := by
        intro n
        have hn := hpar n
        cases hDn : D n with
        | mk q t p =>
          have hq : q % 2 = 0 := by rw [← h0, ← hn, hDn]
          simp only [C, hDn, evenConfig, Config.mk.injEq, and_true]
          omega
      refine hM ⟨C, fun n => ?_⟩
      have hstep := hD n
      rw [← hev n, ← hev (n + 1), next_evenConfig] at hstep
      rcases hnext : M.next (C n) with _ | C'
      · rw [hnext] at hstep; simp at hstep
      · rw [hnext, Option.map_some, Option.some.injEq] at hstep
        exact congrArg some (evenConfig_injective hstep)
    · let C : ℕ → Config := fun n => ⟨(D n).state / 2, fun z => (D n).tape (-z), -(D n).pos⟩
      have hod : ∀ n, oddConfig (C n) = D n := by
        intro n
        have hn := hpar n
        cases hDn : D n with
        | mk q t p =>
          have hq : q % 2 ≠ 0 := by rw [← hn, hDn] at h0; exact h0
          simp only [C, hDn, oddConfig, neg_neg, Config.mk.injEq, and_true]
          omega
      refine hM ⟨C, fun n => ?_⟩
      have hstep := hD n
      rw [← hod n, ← hod (n + 1), next_oddConfig] at hstep
      rcases hnext : M.next (C n) with _ | C'
      · rw [hnext] at hstep; simp at hstep
      · rw [hnext, Option.map_some, Option.some.injEq] at hstep
        exact congrArg some (oddConfig_injective hstep)

theorem pos_le_succ_of_next {M : Machine} {C C' : Config} (h : M.next C = some C') :
    C'.pos ≤ C.pos + 1 := by
  dsimp only [Machine.next] at h
  rcases hl : List.lookup (C.state, C.tape C.pos) M with _ | ⟨b, dir, p⟩
  · rw [hl] at h; simp at h
  · rw [hl] at h
    simp only [Option.map_some, Option.some.injEq] at h
    rcases dir with _ | _
    · rw [← h]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · rw [← h]; simp

theorem pos_add_le_of_run {M : Machine} {D : ℕ → Config}
    (hD : ∀ k, M.next (D k) = some (D (k + 1))) (k : ℕ) :
    ∀ j : ℕ, (D (k + j)).pos ≤ (D k).pos + (j : ℤ)
  | 0 => by simp
  | j + 1 => by
    have h1 := pos_add_le_of_run hD k j
    have h2 := pos_le_succ_of_next (hD (k + j))
    have heq : k + (j + 1) = k + j + 1 := by omega
    rw [heq]
    push_cast
    omega

/-- Largest index `≤ t` where `q` is at most `q₀`. -/
def lastLe (q : ℕ → ℤ) (q₀ : ℤ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if q (t + 1) ≤ q₀ then t + 1 else lastLe q q₀ t

theorem lastLe_spec (q : ℕ → ℤ) {q₀ : ℤ} (h0 : q 0 ≤ q₀) : ∀ t : ℕ,
    lastLe q q₀ t ≤ t ∧ q (lastLe q q₀ t) ≤ q₀ ∧
    ∀ i, lastLe q q₀ t < i → i ≤ t → q₀ < q i
  | 0 => ⟨le_refl 0, h0, fun _ h1 h2 => by omega⟩
  | t + 1 => by
    obtain ⟨h1, h2, h3⟩ := lastLe_spec q h0 t
    dsimp only [lastLe]
    split_ifs with hle
    · exact ⟨le_refl _, hle, fun _ ha hb => by omega⟩
    · refine ⟨by omega, h2, fun i ha hb => ?_⟩
      by_cases hit : i = t + 1
      · subst hit; omega
      · exact h3 i ha (by omega)

/-- For every `n`, an immortal machine and its mirror image have an infinite run that stays at or to the
right of its starting cell during the first `n` steps. -/
theorem exists_nonleft_run {M : Machine} (hM : ¬ M.Mortal) (n : ℕ) :
    ∃ E : ℕ → Config,
      (∀ k, (mirrorUnion M).next (E k) = some (E (k + 1))) ∧
      ∀ k ≤ n, (E 0).pos ≤ (E k).pos := by
  rw [Machine.Mortal, not_not] at hM
  obtain ⟨C, hC⟩ := hM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun k => evenConfig (C k), fun k => by rw [next_evenConfig, hC k]; rfl, ?_⟩
    intro k hk
    have : k = 0 := by omega
    subst this
    exact le_refl _
  · by_cases hlow : ∃ B : ℤ, ∀ k : ℕ, B ≤ (C k).pos
    · classical
      obtain ⟨B, hB⟩ := hlow
      have hex : ∃ m : ℕ, ∃ k : ℕ, ((C k).pos - B).toNat = m := ⟨((C 0).pos - B).toNat, 0, rfl⟩
      obtain ⟨k₀, hk₀⟩ := Nat.find_spec hex
      refine ⟨fun j => evenConfig (C (k₀ + j)),
        fun j => by rw [next_evenConfig, hC (k₀ + j)]; rfl, ?_⟩
      intro j _
      have hmin : Nat.find hex ≤ ((C (k₀ + j)).pos - B).toNat := Nat.find_min' hex ⟨k₀ + j, rfl⟩
      rw [← hk₀] at hmin
      have hb1 := hB k₀
      have hb2 := hB (k₀ + j)
      dsimp only [evenConfig]
      simp only [Nat.add_zero]
      omega
    · push_neg at hlow
      let D : ℕ → Config := fun k => oddConfig (C k)
      have hD : ∀ k, (mirrorUnion M).next (D k) = some (D (k + 1)) := by
        intro k; rw [next_oddConfig, hC k]; rfl
      obtain ⟨K, hK⟩ := hlow ((C 0).pos - (n : ℤ) + 1)
      have hDK : (D 0).pos + (n : ℤ) ≤ (D K).pos := by
        dsimp only [D, oddConfig]
        omega
      let k₀ := lastLe (fun k => (D k).pos) (D 0).pos K
      obtain ⟨hk0_le, hk0_pos, hk0_gt⟩ :=
        lastLe_spec (fun k => (D k).pos) (le_refl (D 0).pos) K
      change k₀ ≤ K at hk0_le
      change (D k₀).pos ≤ (D 0).pos at hk0_pos
      have hk0_lt : k₀ < K := by
        by_contra hge
        have : k₀ = K := by omega
        rw [this] at hk0_pos
        omega
      have hnext_gt : (D 0).pos < (D (k₀ + 1)).pos := hk0_gt (k₀ + 1) (by omega) (by omega)
      have hnext_le : (D (k₀ + 1)).pos ≤ (D k₀).pos + 1 := pos_le_succ_of_next (hD k₀)
      have hk0_eq : (D k₀).pos = (D 0).pos := by omega
      have hspan : (D K).pos ≤ (D k₀).pos + ((K - k₀ : ℕ) : ℤ) := by
        have h := pos_add_le_of_run hD k₀ (K - k₀)
        have heq : k₀ + (K - k₀) = K := by omega
        rwa [heq] at h
      have hn_le : k₀ + n ≤ K := by omega
      refine ⟨fun j => D (k₀ + j), fun j => by simpa only [Nat.add_assoc] using hD (k₀ + j), ?_⟩
      intro j hj
      simp only [Nat.add_zero]
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp
      · have hgt := hk0_gt (k₀ + j) (by omega) (by omega)
        omega

end Mirror

section ImmortalUnbounded

theorem range_succ_cons (m : ℕ) : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    conv_lhs => rw [List.range_succ, ih, List.cons_append]
    conv_rhs => rw [List.range_succ, List.map_append]
    rfl

theorem map_fst_eq_cons {α β : Type*} {xs : List (α × β)} {a : α} {as : List α}
    (h : xs.map Prod.fst = a :: as) : ∃ b xs', xs = (a, b) :: xs' ∧ xs'.map Prod.fst = as := by
  cases xs with
  | nil => simp at h
  | cons p xs' =>
    rcases p with ⟨a', b⟩
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    exact ⟨b, xs', rfl, h2⟩

theorem map_fst_eq_snoc {α β : Type*} {xs : List (α × β)} {as : List α} {a : α}
    (h : xs.map Prod.fst = as ++ [a]) : ∃ xs' b, xs = xs' ++ [(a, b)] ∧ xs'.map Prod.fst = as := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨xs', ⟨a', b⟩, rfl⟩
  · have := congrArg List.length h
    simp at this
  · rw [List.concat_eq_append] at h ⊢
    rw [List.map_append, List.map_singleton] at h
    have h1 := List.append_inj_right' h rfl
    have h2 := List.append_inj_left' h rfl
    simp only [List.cons.injEq, and_true] at h1
    subst h1
    exact ⟨xs', b, rfl, h2⟩

/-- Contribution `4 ^ (c - h)` of one letter of height `h` to the active prefix weight. -/
def cellWeight (c h : ℕ) : ℕ := 4 ^ (c - h)

/-- Potential weight of the active prefix for a top-height bound `c`. -/
def topWeight (c : ℕ) (u : HWord ℕ) : ℕ :=
  (u.map fun z => cellWeight c z.2).sum

@[simp] theorem topWeight_nil (c : ℕ) : topWeight c [] = 0 := rfl

@[simp] theorem topWeight_cons (c : ℕ) (z : ℕ × ℕ) (u : HWord ℕ) :
    topWeight c (z :: u) = cellWeight c z.2 + topWeight c u := rfl

@[simp] theorem topWeight_append (c : ℕ) (u₁ u₂ : HWord ℕ) :
    topWeight c (u₁ ++ u₂) = topWeight c u₁ + topWeight c u₂ := by
  simp [topWeight]

theorem cellWeight_step {c h : ℕ} (hle : h + 1 ≤ c) :
    3 * cellWeight c (h + 1) + 1 ≤ cellWeight c h := by
  dsimp only [cellWeight]
  have heq : c - h = (c - (h + 1)) + 1 := by omega
  have hpos : 1 ≤ 4 ^ (c - (h + 1)) := Nat.one_le_pow _ _ (by omega)
  rw [heq, pow_succ]
  omega

/-- Start word listing the initial state and `L` tape cells to the right. -/
def runStartWord (E : ℕ → Config) (L : ℕ) : List ℕ :=
  stSym (E 0).state :: (List.range L).map fun (i : ℕ) => rightSym ((E 0).tape ((E 0).pos + (i : ℤ)))

/-- Word decomposition tracking `k` steps of a non-leftward run `E` of `M'`. -/
structure RunWord (M' : Machine) (E : ℕ → Config) (L k : ℕ) where
  dk : ℕ
  uL : HWord ℕ
  hq : ℕ
  uR : HWord ℕ
  wR : HWord ℕ
  hdk_le : dk ≤ k
  hpos_eq : (E k).pos = (E 0).pos + (dk : ℤ)
  hreach : ReflTransGen (TStep (listSystem (machineRules M')))
    (start (runStartWord E L)) (uL ++ [(stSym (E k).state, hq)] ++ uR ++ wR)
  huL_fst : uL.map Prod.fst =
    (List.range dk).map fun (i : ℕ) => leftSym ((E k).tape ((E 0).pos + (i : ℤ)))
  huL_mem : ∀ i < dk, (E k).tape ((E 0).pos + (i : ℤ)) ∈ M'.letters
  hR_fst : (uR ++ wR).map Prod.fst =
    (List.range (L - dk)).map fun (i : ℕ) => rightSym ((E k).tape ((E k).pos + (i : ℤ)))

def RunWord.pref {M' : Machine} {E : ℕ → Config} {L k : ℕ} (S : RunWord M' E L k) : HWord ℕ :=
  S.uL ++ [(stSym (E k).state, S.hq)] ++ S.uR

def RunWord.init (M' : Machine) (E : ℕ → Config) (L : ℕ) : RunWord M' E L 0 where
  dk := 0
  uL := []
  hq := 0
  uR := []
  wR := start ((List.range L).map fun (i : ℕ) => rightSym ((E 0).tape ((E 0).pos + (i : ℤ))))
  hdk_le := le_refl 0
  hpos_eq := by simp
  hreach := ReflTransGen.refl
  huL_fst := by simp
  huL_mem := by intro i hi; omega
  hR_fst := by simp [start, List.map_map, Function.comp_def]

theorem RunWord.step {M' : Machine} {E : ℕ → Config} {L k c : ℕ}
    (S : RunWord M' E L k) (hL : k < L)
    (hnext : M'.next (E k) = some (E (k + 1)))
    (hnonleft : (E 0).pos ≤ (E (k + 1)).pos)
    (hc : TopBoundedBy (listSystem (machineRules M')) c) :
    ∃ S' : RunWord M' E L (k + 1), topWeight c S'.pref + 1 ≤ topWeight c S.pref := by
  dsimp only [Machine.next] at hnext
  rcases hlook : List.lookup ((E k).state, (E k).tape (E k).pos) M' with _ | ⟨b, dir, p⟩
  · rw [hlook] at hnext; simp at hnext
  rw [hlook, Option.map_some, Option.some.injEq] at hnext
  have hst1 : (E (k + 1)).state = p := by rw [← hnext]
  have htape1 : (E (k + 1)).tape = Function.update (E k).tape (E k).pos b := by rw [← hnext]
  have hpos1 : (E (k + 1)).pos = if dir then (E k).pos + 1 else (E k).pos - 1 := by rw [← hnext]
  have hb_mem : b ∈ M'.letters := (mem_letters_of_lookup hlook).2
  set a := (E k).tape (E k).pos
  have hdk_lt : S.dk < L := lt_of_le_of_lt S.hdk_le hL
  have hLsub : L - S.dk = (L - S.dk - 1) + 1 := by omega
  have hRhead : (S.uR ++ S.wR).map Prod.fst =
      rightSym a :: (List.range (L - S.dk - 1)).map fun (i : ℕ) =>
        rightSym ((E k).tape ((E k).pos + 1 + (i : ℤ))) := by
    have h := S.hR_fst
    rw [hLsub, range_succ_cons, List.map_cons, List.map_map] at h
    simpa [a, Function.comp_def, add_assoc, add_comm (1 : ℤ)] using h
  cases dir
  · rw [if_neg Bool.false_ne_true] at hpos1
    have hdk_pos : 1 ≤ S.dk := by
      have := S.hpos_eq
      omega
    let dk' := S.dk - 1
    have hdk_eq : S.dk = dk' + 1 := by omega
    have hpos_eq' : (E (k + 1)).pos = (E 0).pos + (dk' : ℤ) := by
      have := S.hpos_eq
      omega
    let c_let := (E k).tape ((E 0).pos + (dk' : ℤ))
    have hc_mem : c_let ∈ M'.letters := S.huL_mem dk' (by omega)
    have hrule : listSystem (machineRules M')
        [leftSym c_let, stSym (E k).state, rightSym a] [stSym p, rightSym c_let, rightSym b] := by
      refine mem_machineRules_iff.2 ⟨(E k).state, a, (b, false, p), hlook, ?_⟩
      simp only [entryRules, Bool.false_eq_true, ↓reduceIte, List.mem_map]
      exact ⟨c_let, hc_mem, rfl⟩
    have huL_split : S.uL.map Prod.fst =
        ((List.range dk').map fun (i : ℕ) => leftSym ((E k).tape ((E 0).pos + (i : ℤ)))) ++
          [leftSym c_let] := by
      have h := S.huL_fst
      rw [hdk_eq, List.range_succ, List.map_append, List.map_singleton] at h
      exact h
    obtain ⟨uL', hc_h, huL_eq, huL'_fst⟩ := map_fst_eq_snoc huL_split
    have huL'_fst1 : uL'.map Prod.fst =
        (List.range dk').map fun (i : ℕ) => leftSym ((E (k + 1)).tape ((E 0).pos + (i : ℤ))) := by
      rw [huL'_fst, htape1]
      refine List.map_congr_left fun i hi => ?_
      have hi' := List.mem_range.1 hi
      have hne : (E 0).pos + (i : ℤ) ≠ (E k).pos := by have := S.hpos_eq; omega
      rw [Function.update_of_ne hne]
    have huL'_mem1 : ∀ i < dk', (E (k + 1)).tape ((E 0).pos + (i : ℤ)) ∈ M'.letters := by
      intro i hi
      rw [htape1, Function.update_of_ne (by have := S.hpos_eq; omega)]
      exact S.huL_mem i (by omega)
    have hR_tail_eq : rightSym c_let :: rightSym b ::
        ((List.range (L - S.dk - 1)).map fun (i : ℕ) => rightSym ((E k).tape ((E k).pos + 1 + (i : ℤ)))) =
        (List.range (L - dk')).map fun (i : ℕ) => rightSym ((E (k + 1)).tape ((E (k + 1)).pos + (i : ℤ))) := by
      have hLdk' : L - dk' = ((L - S.dk - 1) + 1) + 1 := by omega
      rw [hLdk', range_succ_cons, List.map_cons, List.map_map, range_succ_cons, List.map_cons, List.map_map]
      simp only [Nat.cast_zero, add_zero, Function.comp_def, List.cons.injEq]
      refine ⟨?_, ?_, ?_⟩
      · rw [htape1, hpos1, Function.update_of_ne (by omega)]
        have heq : (E k).pos - 1 = (E 0).pos + (dk' : ℤ) := by have := S.hpos_eq; omega
        rw [heq]
      · have heq : (E (k + 1)).pos + ((0 + 1 : ℕ) : ℤ) = (E k).pos := by omega
        rw [heq, htape1, Function.update_self]
      · refine List.map_congr_left fun i _ => ?_
        have heq : (E (k + 1)).pos + ((i + 1 + 1 : ℕ) : ℤ) = (E k).pos + 1 + (i : ℤ) := by
          push_cast; omega
        rw [heq, htape1, Function.update_of_ne (by omega)]
    rcases huR_cases : S.uR with _ | ⟨za, uR'⟩
    · rw [huR_cases, List.nil_append] at hRhead
      obtain ⟨ha_h, wR', hwR_eq, hwR'_fst⟩ := map_fst_eq_cons hRhead
      have hstep : TStep (listSystem (machineRules M'))
          (S.uL ++ [(stSym (E k).state, S.hq)] ++ S.uR ++ S.wR)
          (uL' ++ [(stSym (E (k + 1)).state, hc_h + 1)] ++
            [(rightSym c_let, hc_h + 1), (rightSym b, hc_h + 1)] ++ wR') := by
        rw [huL_eq, huR_cases, hwR_eq, hst1]
        have h1 : (uL' ++ [(leftSym c_let, hc_h)]) ++ [(stSym (E k).state, S.hq)] ++ [] ++
            ((rightSym a, ha_h) :: wR') =
            uL' ++ (leftSym c_let, hc_h) :: [(stSym (E k).state, S.hq), (rightSym a, ha_h)] ++ wR' := by
          simp [List.append_assoc]
        have h2 : uL' ++ [(stSym p, hc_h + 1)] ++
            [(rightSym c_let, hc_h + 1), (rightSym b, hc_h + 1)] ++ wR' =
            uL' ++ ([stSym p, rightSym c_let, rightSym b].map fun x => (x, hc_h + 1)) ++ wR' := by
          simp [List.append_assoc]
        rw [h1, h2]
        exact TStep.mk hrule uL' (leftSym c_let) hc_h
          [(stSym (E k).state, S.hq), (rightSym a, ha_h)] wR' rfl
      have hreach' := S.hreach.tail hstep
      have hle_c : hc_h + 1 ≤ c :=
        hc (runStartWord E L) _ hreach' (stSym (E (k + 1)).state, hc_h + 1) (by simp)
      refine ⟨⟨dk', uL', hc_h + 1, [(rightSym c_let, hc_h + 1), (rightSym b, hc_h + 1)], wR',
        by have := S.hdk_le; omega, hpos_eq', hreach', huL'_fst1, huL'_mem1, ?_⟩, ?_⟩
      · simp only [List.cons_append, List.nil_append, List.map_cons, hwR'_fst]
        exact hR_tail_eq
      · dsimp only [RunWord.pref]
        rw [huL_eq, huR_cases]
        have := cellWeight_step hle_c
        simp only [topWeight_append, topWeight_cons, topWeight_nil]
        omega
    · rw [huR_cases, List.cons_append, List.map_cons, List.cons.injEq] at hRhead
      rcases za with ⟨za_s, ha_h⟩
      obtain ⟨rfl, htail_fst⟩ := hRhead
      have hstep : TStep (listSystem (machineRules M'))
          (S.uL ++ [(stSym (E k).state, S.hq)] ++ S.uR ++ S.wR)
          (uL' ++ [(stSym (E (k + 1)).state, hc_h + 1)] ++
            ((rightSym c_let, hc_h + 1) :: (rightSym b, hc_h + 1) :: uR') ++ S.wR) := by
        rw [huL_eq, huR_cases, hst1]
        have h1 : (uL' ++ [(leftSym c_let, hc_h)]) ++ [(stSym (E k).state, S.hq)] ++
            ((rightSym a, ha_h) :: uR') ++ S.wR =
            uL' ++ (leftSym c_let, hc_h) :: [(stSym (E k).state, S.hq), (rightSym a, ha_h)] ++
              (uR' ++ S.wR) := by
          simp [List.append_assoc]
        have h2 : uL' ++ [(stSym p, hc_h + 1)] ++
            ((rightSym c_let, hc_h + 1) :: (rightSym b, hc_h + 1) :: uR') ++ S.wR =
            uL' ++ ([stSym p, rightSym c_let, rightSym b].map fun x => (x, hc_h + 1)) ++
              (uR' ++ S.wR) := by
          simp [List.append_assoc]
        rw [h1, h2]
        exact TStep.mk hrule uL' (leftSym c_let) hc_h
          [(stSym (E k).state, S.hq), (rightSym a, ha_h)] (uR' ++ S.wR) rfl
      have hreach' := S.hreach.tail hstep
      have hle_c : hc_h + 1 ≤ c :=
        hc (runStartWord E L) _ hreach' (stSym (E (k + 1)).state, hc_h + 1) (by simp)
      refine ⟨⟨dk', uL', hc_h + 1, (rightSym c_let, hc_h + 1) :: (rightSym b, hc_h + 1) :: uR', S.wR,
        by have := S.hdk_le; omega, hpos_eq', hreach', huL'_fst1, huL'_mem1, ?_⟩, ?_⟩
      · simp only [List.cons_append, List.map_cons, htail_fst]
        exact hR_tail_eq
      · dsimp only [RunWord.pref]
        rw [huL_eq, huR_cases]
        have := cellWeight_step hle_c
        simp only [topWeight_append, topWeight_cons, topWeight_nil]
        omega
  · rw [if_pos rfl] at hpos1
    let dk' := S.dk + 1
    have hpos_eq' : (E (k + 1)).pos = (E 0).pos + (dk' : ℤ) := by
      have := S.hpos_eq
      dsimp only [dk']
      push_cast
      omega
    have hrule : listSystem (machineRules M')
        [stSym (E k).state, rightSym a] [leftSym b, stSym p] := by
      refine mem_machineRules_iff.2 ⟨(E k).state, a, (b, true, p), hlook, ?_⟩
      simp [entryRules]
    have huL'_fst1 : (S.uL ++ [(leftSym b, S.hq + 1)]).map Prod.fst =
        (List.range dk').map fun (i : ℕ) => leftSym ((E (k + 1)).tape ((E 0).pos + (i : ℤ))) := by
      rw [List.map_append, List.map_singleton, S.huL_fst]
      dsimp only [dk']
      rw [List.range_succ, List.map_append, List.map_singleton, htape1]
      congr 1
      · refine List.map_congr_left fun i hi => ?_
        have hi' := List.mem_range.1 hi
        rw [Function.update_of_ne (by have := S.hpos_eq; omega)]
      · simp only [List.cons.injEq, and_true]
        rw [← S.hpos_eq, Function.update_self]
    have huL'_mem1 : ∀ i < dk', (E (k + 1)).tape ((E 0).pos + (i : ℤ)) ∈ M'.letters := by
      intro i hi
      dsimp only [dk'] at hi
      rw [htape1]
      by_cases hik : i = S.dk
      · subst hik
        rw [← S.hpos_eq, Function.update_self]
        exact hb_mem
      · rw [Function.update_of_ne (by have := S.hpos_eq; omega)]
        exact S.huL_mem i (by omega)
    have hR_tail_eq :
        ((List.range (L - S.dk - 1)).map fun (i : ℕ) => rightSym ((E k).tape ((E k).pos + 1 + (i : ℤ)))) =
        (List.range (L - dk')).map fun (i : ℕ) => rightSym ((E (k + 1)).tape ((E (k + 1)).pos + (i : ℤ))) := by
      have hLdk' : L - dk' = L - S.dk - 1 := by dsimp [dk']; omega
      rw [hLdk', htape1, hpos1]
      refine List.map_congr_left fun i _ => ?_
      rw [Function.update_of_ne (by omega)]
    rcases huR_cases : S.uR with _ | ⟨za, uR'⟩
    · rw [huR_cases, List.nil_append] at hRhead
      obtain ⟨ha_h, wR', hwR_eq, hwR'_fst⟩ := map_fst_eq_cons hRhead
      have hstep : TStep (listSystem (machineRules M'))
          (S.uL ++ [(stSym (E k).state, S.hq)] ++ S.uR ++ S.wR)
          ((S.uL ++ [(leftSym b, S.hq + 1)]) ++ [(stSym (E (k + 1)).state, S.hq + 1)] ++ [] ++ wR') := by
        rw [huR_cases, hwR_eq, hst1]
        have h1 : S.uL ++ [(stSym (E k).state, S.hq)] ++ [] ++ ((rightSym a, ha_h) :: wR') =
            S.uL ++ (stSym (E k).state, S.hq) :: [(rightSym a, ha_h)] ++ wR' := by
          simp [List.append_assoc]
        have h2 : (S.uL ++ [(leftSym b, S.hq + 1)]) ++ [(stSym p, S.hq + 1)] ++ [] ++ wR' =
            S.uL ++ ([leftSym b, stSym p].map fun x => (x, S.hq + 1)) ++ wR' := by
          simp [List.append_assoc]
        rw [h1, h2]
        exact TStep.mk hrule S.uL (stSym (E k).state) S.hq [(rightSym a, ha_h)] wR' rfl
      have hreach' := S.hreach.tail hstep
      have hle_c : S.hq + 1 ≤ c :=
        hc (runStartWord E L) _ hreach' (stSym (E (k + 1)).state, S.hq + 1) (by simp)
      refine ⟨⟨dk', S.uL ++ [(leftSym b, S.hq + 1)], S.hq + 1, [], wR',
        Nat.succ_le_succ S.hdk_le, hpos_eq', hreach', huL'_fst1, huL'_mem1, ?_⟩, ?_⟩
      · simpa only [List.nil_append, hwR'_fst] using hR_tail_eq
      · dsimp only [RunWord.pref]
        rw [huR_cases]
        have := cellWeight_step hle_c
        simp only [topWeight_append, topWeight_cons, topWeight_nil]
        omega
    · rw [huR_cases, List.cons_append, List.map_cons, List.cons.injEq] at hRhead
      rcases za with ⟨za_s, ha_h⟩
      obtain ⟨rfl, htail_fst⟩ := hRhead
      have hstep : TStep (listSystem (machineRules M'))
          (S.uL ++ [(stSym (E k).state, S.hq)] ++ S.uR ++ S.wR)
          ((S.uL ++ [(leftSym b, S.hq + 1)]) ++ [(stSym (E (k + 1)).state, S.hq + 1)] ++ uR' ++ S.wR) := by
        rw [huR_cases, hst1]
        have h1 : S.uL ++ [(stSym (E k).state, S.hq)] ++ ((rightSym a, ha_h) :: uR') ++ S.wR =
            S.uL ++ (stSym (E k).state, S.hq) :: [(rightSym a, ha_h)] ++ (uR' ++ S.wR) := by
          simp [List.append_assoc]
        have h2 : (S.uL ++ [(leftSym b, S.hq + 1)]) ++ [(stSym p, S.hq + 1)] ++ uR' ++ S.wR =
            S.uL ++ ([leftSym b, stSym p].map fun x => (x, S.hq + 1)) ++ (uR' ++ S.wR) := by
          simp [List.append_assoc]
        rw [h1, h2]
        exact TStep.mk hrule S.uL (stSym (E k).state) S.hq [(rightSym a, ha_h)] (uR' ++ S.wR) rfl
      have hreach' := S.hreach.tail hstep
      have hle_c : S.hq + 1 ≤ c :=
        hc (runStartWord E L) _ hreach' (stSym (E (k + 1)).state, S.hq + 1) (by simp)
      refine ⟨⟨dk', S.uL ++ [(leftSym b, S.hq + 1)], S.hq + 1, uR', S.wR,
        Nat.succ_le_succ S.hdk_le, hpos_eq', hreach', huL'_fst1, huL'_mem1, ?_⟩, ?_⟩
      · simpa only [htail_fst] using hR_tail_eq
      · dsimp only [RunWord.pref]
        rw [huR_cases]
        have := cellWeight_step hle_c
        simp only [topWeight_append, topWeight_cons, topWeight_nil]
        omega

theorem run_steps_le_four_pow {M' : Machine} {E : ℕ → Config} {n c : ℕ}
    (hE : ∀ k, M'.next (E k) = some (E (k + 1)))
    (hpos : ∀ k ≤ n, (E 0).pos ≤ (E k).pos)
    (hc : TopBoundedBy (listSystem (machineRules M')) c) :
    n ≤ 4 ^ c := by
  have hiter : ∀ k ≤ n, ∃ S : RunWord M' E (n + 1) k, topWeight c S.pref + k ≤ 4 ^ c := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨RunWord.init M' E (n + 1), ?_⟩
      simp [RunWord.init, RunWord.pref, cellWeight]
    | succ k ih =>
      intro hkn
      obtain ⟨S, hSw⟩ := ih (by omega)
      obtain ⟨S', hS'⟩ := S.step (by omega) (hE k) (hpos (k + 1) hkn) hc
      exact ⟨S', by omega⟩
  obtain ⟨S, hSw⟩ := hiter n (le_refl n)
  omega

/-- If a machine is not mortal, the system of the union with its mirror image is not top-bounded. -/
theorem not_topBounded_mirrorUnion {M : Machine} (hM : ¬ M.Mortal) :
    ¬ TopBounded (listSystem (machineRules (mirrorUnion M))) := by
  rintro ⟨c, hc⟩
  obtain ⟨E, hE, hpos⟩ := exists_nonleft_run hM (4 ^ c + 1)
  have hle := run_steps_le_four_pow hE hpos hc
  omega

end ImmortalUnbounded

section Undecidability

theorem primrec_list₂ {α β : Type*} [Primcodable α] [Primcodable β] {f g : α → β}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => [f a, g a] :=
  Primrec.list_cons.comp hf (Primrec.list_cons.comp hg (Primrec.const []))

theorem primrec_list₃ {α β : Type*} [Primcodable α] [Primcodable β] {f g h : α → β}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) : Primrec fun a => [f a, g a, h a] :=
  Primrec.list_cons.comp hf (primrec_list₂ hg hh)

theorem primrec_stSym : Primrec stSym :=
  Primrec.nat_mul.comp (Primrec.const 3) Primrec.id

theorem primrec_leftSym : Primrec leftSym :=
  Primrec.succ.comp primrec_stSym

theorem primrec_rightSym : Primrec rightSym :=
  Primrec.succ.comp primrec_leftSym

theorem primrec_mirrorUnion : Primrec mirrorUnion := by
  refine Primrec.list_flatMap Primrec.id ?_
  let T := Machine × ((ℕ × ℕ) × (ℕ × Bool × ℕ))
  have t : Primrec fun x : T => x.2 := Primrec.snd
  have hq : Primrec fun x : T => x.2.1.1 := Primrec.fst.comp (Primrec.fst.comp t)
  have ha : Primrec fun x : T => x.2.1.2 := Primrec.snd.comp (Primrec.fst.comp t)
  have hb : Primrec fun x : T => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp t)
  have hdir : Primrec fun x : T => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp t))
  have hp : Primrec fun x : T => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp t))
  have he1 := ((Primrec.nat_double.comp hq).pair ha).pair
    (hb.pair (hdir.pair (Primrec.nat_double.comp hp)))
  have he2 := ((Primrec.nat_double_succ.comp hq).pair ha).pair
    (hb.pair ((Primrec.not.comp hdir).pair (Primrec.nat_double_succ.comp hp)))
  exact (primrec_list₂ he1 he2).to₂

theorem primrec_letters : Primrec Machine.letters := by
  refine Primrec.list_flatMap Primrec.id ?_
  let T := Machine × ((ℕ × ℕ) × (ℕ × Bool × ℕ))
  have t : Primrec fun x : T => x.2 := Primrec.snd
  exact (primrec_list₂ (Primrec.snd.comp (Primrec.fst.comp t))
    (Primrec.fst.comp (Primrec.snd.comp t))).to₂

theorem primrec_entryRules :
    Primrec fun x : List ℕ × (ℕ × ℕ) × (ℕ × Bool × ℕ) => entryRules x.1 x.2.1 x.2.2 := by
  let X := List ℕ × (ℕ × ℕ) × (ℕ × Bool × ℕ)
  have hlet : Primrec fun x : X => x.1 := Primrec.fst
  have hq : Primrec fun x : X => x.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have ha : Primrec fun x : X => x.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hb : Primrec fun x : X => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hdir : Primrec fun x : X => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hp : Primrec fun x : X => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hcond : PrimrecPred fun x : X => x.2.2.2.1 = true :=
    Primrec.eq.comp hdir (Primrec.const true)
  have hthen : Primrec fun x : X =>
      [([stSym x.2.1.1, rightSym x.2.1.2], [leftSym x.2.2.1, stSym x.2.2.2.2])] :=
    Primrec.list_cons.comp
      ((primrec_list₂ (primrec_stSym.comp hq) (primrec_rightSym.comp ha)).pair
        (primrec_list₂ (primrec_leftSym.comp hb) (primrec_stSym.comp hp)))
      (Primrec.const [])
  have helse : Primrec fun x : X =>
      x.1.map fun c =>
        ([leftSym c, stSym x.2.1.1, rightSym x.2.1.2],
         [stSym x.2.2.2.2, rightSym c, rightSym x.2.2.1]) := by
    refine Primrec.list_map hlet ?_
    let Y := X × ℕ
    have hx : Primrec fun y : Y => y.1 := Primrec.fst
    have hc : Primrec fun y : Y => y.2 := Primrec.snd
    exact ((primrec_list₃ (primrec_leftSym.comp hc)
        (primrec_stSym.comp (hq.comp hx)) (primrec_rightSym.comp (ha.comp hx))).pair
      (primrec_list₃ (primrec_stSym.comp (hp.comp hx))
        (primrec_rightSym.comp hc) (primrec_rightSym.comp (hb.comp hx)))).to₂
  exact Primrec.ite hcond hthen helse

theorem lookup_decEq_eq (k : ℕ × ℕ) :
    ∀ (L : Machine), @List.lookup (ℕ × ℕ) _ instBEqOfDecidableEq k L = List.lookup k L
  | [] => rfl
  | p :: L => by
    simp only [List.lookup]
    by_cases h : k = p.1
    · rw [h, @beq_self_eq_true (ℕ × ℕ) instBEqOfDecidableEq _ p.1, beq_self_eq_true]
    · rw [@beq_false_of_ne (ℕ × ℕ) instBEqOfDecidableEq _ _ _ h, beq_false_of_ne h]
      exact lookup_decEq_eq k L

theorem primrec_machineRules : Primrec machineRules := by
  refine Primrec.list_flatMap Primrec.id ?_
  let T := Machine × ((ℕ × ℕ) × (ℕ × Bool × ℕ))
  have hM : Primrec fun p : T => p.1 := Primrec.fst
  have hk : Primrec fun p : T => p.2.1 := Primrec.fst.comp Primrec.snd
  have hlook : Primrec fun p : T => List.lookup p.2.1 p.1 :=
    (Primrec.listLookup.comp hk hM).of_eq fun p => lookup_decEq_eq p.2.1 p.1
  have hbody : Primrec₂ fun (p : T) (val : ℕ × Bool × ℕ) => entryRules p.1.letters p.2.1 val := by
    have hp1 : Primrec fun u : T × (ℕ × Bool × ℕ) => u.1 := Primrec.fst
    have hval : Primrec fun u : T × (ℕ × Bool × ℕ) => u.2 := Primrec.snd
    exact (primrec_entryRules.comp
      ((primrec_letters.comp (hM.comp hp1)).pair ((hk.comp hp1).pair hval))).to₂
  have key := Primrec.option_casesOn hlook (Primrec.const ([] : List (List ℕ × List ℕ))) hbody
  refine Primrec.of_eq key fun p => ?_
  dsimp only
  cases List.lookup p.2.1 p.1 <;> rfl

/-- Rules of the disjoint union of a machine and its mirror image. -/
def mirrorRules (M : Machine) : List (List ℕ × List ℕ) :=
  machineRules (mirrorUnion M)

theorem primrec_mirrorRules : Primrec mirrorRules :=
  primrec_machineRules.comp primrec_mirrorUnion

theorem mortal_iff_topBounded_mirrorRules (M : Machine) :
    M.Mortal ↔
      (∀ p ∈ mirrorRules M, p.1.length = p.2.length) ∧ TopBounded (listSystem (mirrorRules M)) := by
  constructor
  · intro hM
    exact ⟨machineRules_length_eq (mirrorUnion M),
      topBounded_of_mortal ((mirrorUnion_mortal_iff M).2 hM)⟩
  · rintro ⟨-, htop⟩
    by_contra hnot
    exact not_topBounded_mirrorUnion hnot htop

/-- Top-boundedness is undecidable for finite length-preserving systems, by the theorem of Hooper on the
immortality problem. -/
theorem not_computable_topBounded (hooper : ¬ ComputablePred Machine.Mortal) :
    ¬ ComputablePred fun R : List (List ℕ × List ℕ) =>
      (∀ p ∈ R, p.1.length = p.2.length) ∧ TopBounded (listSystem R) := by
  intro h
  exact hooper (ComputablePred.computable_of_manyOneReducible
    ⟨mirrorRules, primrec_mirrorRules.to_comp, mortal_iff_topBounded_mirrorRules⟩ h)

end Undecidability

end ObservationBoundary.Meta.MatchBounds
