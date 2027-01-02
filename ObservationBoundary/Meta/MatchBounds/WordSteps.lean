/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatchBounds.TileSystems
import Mathlib.Data.List.Cycle
import Mathlib.Computability.DFA

set_option autoImplicit false

/-!
# Steps on words, change heights, cyclic words and periodic tilings

The definitions for the lengths of derivations, for change heights, for inverse systems, for the
preservation of regular languages, for cyclic words and for periodic tilings of the plane.
-/

namespace ObservationBoundary.Meta.MatchBounds

open Relation

variable {α : Type*} {V H : Type*}

/-- One rewriting step on words. -/
inductive Step (R : List α → List α → Prop) : List α → List α → Prop
  | mk {l r : List α} (rule : R l r) (x y : List α) : Step R (x ++ l ++ y) (x ++ r ++ y)

/-- `Derives R k w v` states that some derivation from `w` to `v` has exactly `k` steps. -/
inductive Derives (R : List α → List α → Prop) : ℕ → List α → List α → Prop
  | refl (w : List α) : Derives R 0 w w
  | tail {k : ℕ} {w u v : List α} (h : Derives R k w u) (st : Step R u v) : Derives R (k + 1) w v

/-- A step with change heights: the new letter at each position gets the height of the replaced letter at
this position plus one. Both sides of the rule have the same length. -/
inductive CStep (R : List α → List α → Prop) : HWord α → HWord α → Prop
  | mk {l r : List α} (rule : R l r) (len : l.length = r.length) (x u y : HWord α)
      (letters : u.map Prod.fst = l) :
      CStep R (x ++ u ++ y) (x ++ r.zip (u.map fun a => a.2 + 1) ++ y)

/-- All change heights that are reachable from heights zero are at most `c`. -/
def ChangeBoundedBy (R : List α → List α → Prop) (c : ℕ) : Prop :=
  ∀ (w : List α) (v : HWord α), ReflTransGen (CStep R) (start w) v → ∀ a ∈ v, a.2 ≤ c

/-- The reachable change heights have a common bound. -/
def ChangeBounded (R : List α → List α → Prop) : Prop := ∃ c, ChangeBoundedBy R c

/-- The square with `s` rows and `s` columns. -/
def square (s : ℕ) : Set (ℤ × ℤ) := {p | 0 ≤ p.1 ∧ p.1 < s ∧ 0 ≤ p.2 ∧ p.2 < s}

/-- The rules read from right to left. -/
def inverse (R : List α → List α → Prop) : List α → List α → Prop := fun l r => R r l

/-- The words that are reachable from a regular language form a regular language. -/
def PreservesRegular (R : List α → List α → Prop) : Prop :=
  ∀ L : Language α, L.IsRegular → Language.IsRegular ({v | ∃ w ∈ L, ReflTransGen (Step R) w v} : Language α)

/-- One rewriting step on cyclic words. -/
inductive CycleStep (R : List α → List α → Prop) : Cycle α → Cycle α → Prop
  | mk {l r : List α} (rule : R l r) (x : List α) : CycleStep R (↑(l ++ x)) (↑(r ++ x))

/-- No infinite sequence of steps on cyclic words exists. -/
def TerminatesOnCycles (R : List α → List α → Prop) : Prop :=
  ¬ ∃ f : ℕ → Cycle α, ∀ n, CycleStep R (f n) (f (n + 1))

/-- The set `W` has a tiling of the plane with a common period `N` in both directions. -/
def TilesPeriodically (W : Set (Tile V H)) : Prop :=
  ∃ (f : ℤ → ℤ → Tile V H) (N : ℕ), 0 < N ∧ (∀ i j, f i j ∈ W) ∧
    (∀ i j, (f i j).east = (f i (j + 1)).west) ∧ (∀ i j, (f i j).south = (f (i + 1) j).north) ∧
    ∀ i j, f (i + N) j = f i j ∧ f i (j + N) = f i j

/-- No infinite sequence of steps on words exists. -/
def Terminates (R : List α → List α → Prop) : Prop := ¬ ∃ f : ℕ → List α, ∀ n, Step R (f n) (f (n + 1))

/-- No algorithm decides `P` on the class `K`. An algorithm is a partial recursive function with values in
`Bool`. It halts on each member of `K`, and its value there is `true` exactly if `P` holds. -/
def UndecidableOn {γ : Type*} [Primcodable γ] (K P : γ → Prop) : Prop :=
  ¬ ∃ f : γ →. Bool, Partrec f ∧ ∀ a, K a → ∃ b ∈ f a, (b = true ↔ P a)

/-- A partial algorithm that halts on all inputs with the truth value of `P` decides `P`. -/
theorem computablePred_of_partrec {γ : Type*} [Primcodable γ] {P : γ → Prop} {f : γ →. Bool} (hf : Partrec f)
    (h : ∀ a, ∃ b ∈ f a, (b = true ↔ P a)) : ComputablePred P := by
  classical
  refine ⟨fun a => inferInstance, hf.of_eq_tot fun a => ?_⟩
  obtain ⟨b, hb, e⟩ := h a
  rwa [← Bool.eq_iff_iff.2 (e.trans decide_eq_true_iff.symm)]

/-- A step with change heights stays one under a renaming of the letters. -/
theorem CStep.map {β : Type*} {R : List α → List α → Prop} {S : List β → List β → Prop} (σ : α → β)
    (h : ∀ l r, R l r → S (l.map σ) (r.map σ)) {u v : HWord α} (st : CStep R u v) :
    CStep S (u.map (Prod.map σ id)) (v.map (Prod.map σ id)) := by
  obtain ⟨rule, len, x, u, y, letters⟩ := st
  rename_i l r
  have e : (r.zip (u.map fun a => a.2 + 1)).map (Prod.map σ id) =
      (r.map σ).zip ((u.map (Prod.map σ id)).map fun a => a.2 + 1) := by
    rw [List.zip_map_left, List.map_map]
    rfl
  rw [List.map_append, List.map_append, List.map_append, List.map_append, e]
  refine CStep.mk (h l r rule) (by simpa using len) _ _ _ ?_
  rw [← letters]
  simp [List.map_map, Function.comp_def]

/-- Change heights pass through every renaming of the letters. -/
theorem ChangeBoundedBy.of_map {β : Type*} {R : List α → List α → Prop} {S : List β → List β → Prop}
    (σ : α → β) (h : ∀ l r, R l r → S (l.map σ) (r.map σ)) {c : ℕ} (hS : ChangeBoundedBy S c) :
    ChangeBoundedBy R c := by
  intro w v hv a ha
  have hs : (start w).map (Prod.map σ id) = start (w.map σ) := by
    simp [start, List.map_map, Function.comp_def]
  have key := ReflTransGen.lift (List.map (Prod.map σ id)) (fun _ _ st => CStep.map σ h st) hv
  rw [hs] at key
  exact hS (w.map σ) _ key (Prod.map σ id a) (List.mem_map_of_mem ha)

theorem Derives.reach {R : List α → List α → Prop} {k : ℕ} {w v : List α} (h : Derives R k w v) :
    ReflTransGen (Step R) w v := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ st ih => exact ih.tail st

theorem exists_derives_iff {R : List α → List α → Prop} {w v : List α} :
    (∃ k, Derives R k w v) ↔ ReflTransGen (Step R) w v := by
  refine ⟨fun ⟨_, h⟩ => h.reach, fun h => ?_⟩
  induction h with
  | refl => exact ⟨0, .refl w⟩
  | tail _ st ih => obtain ⟨k, h⟩ := ih; exact ⟨k + 1, h.tail st⟩

/-- A periodic tiling is a tiling of the plane. -/
theorem TilesPeriodically.tiles {W : Set (Tile V H)} (h : TilesPeriodically W) : Tiles W Set.univ := by
  obtain ⟨f, _, _, h1, h2, h3, _⟩ := h
  exact ⟨f, fun i j _ => h1 i j, fun i j _ _ => h2 i j, fun i j _ _ => h3 i j⟩

end ObservationBoundary.Meta.MatchBounds
