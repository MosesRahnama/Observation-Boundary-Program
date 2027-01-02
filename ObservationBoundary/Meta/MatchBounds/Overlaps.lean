/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatchBounds.InverseSystems
import ObservationBoundary.Meta.MatchBounds.Lengths

set_option autoImplicit false

namespace ObservationBoundary.Meta.MatchBounds
open Relation

/-!
# Systems without overlaps

Each step of the rules of a list of tiles lowers the number of pairs of an even letter and a later odd letter
by one. Each step of the inverse rules lowers the number of pairs of an odd letter and a later even letter by
one. So both systems terminate. If each two neighboring sides of a tile determine the tile, then both systems
have no overlaps, so both are confluent. Hence match-boundedness stays undecidable for these systems.
-/

/-- Two words with a common predecessor have a common successor. -/
def Confluent {α : Type*} (R : List α → List α → Prop) : Prop :=
  ∀ u v w, ReflTransGen (Step R) u v → ReflTransGen (Step R) u w →
    ∃ t, ReflTransGen (Step R) v t ∧ ReflTransGen (Step R) w t

/-- No nonempty proper suffix of a left side is a prefix of a left side, and a left side that is a factor of
another left side belongs to the same rule. -/
structure NoOverlaps {α : Type*} (R : List α → List α → Prop) : Prop where
  proper : ∀ l r l' r' x y z, R l r → R l' r' → l = x ++ y → l' = y ++ z → x ≠ [] → z ≠ [] → y = []
  factor : ∀ l r l' r', R l r → R l' r' → l <:+: l' → l = l' ∧ r = r'

/-- Two neighboring sides of a tile determine the tile within the list. -/
def FourWayDeterministic (L : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ s ∈ L, ∀ t ∈ L, (s.1 = t.1 ∧ s.2.1 = t.2.1) ∨ (s.2.1 = t.2.1 ∧ s.2.2.2 = t.2.2.2) ∨
    (s.2.2.1 = t.2.2.1 ∧ s.2.2.2 = t.2.2.2) ∨ (s.1 = t.1 ∧ s.2.2.1 = t.2.2.1) → s = t

/-- The number of pairs of a letter with `p` and a later letter without `p`. -/
def pairsBefore (p : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | a :: w => (if p a then w.countP (fun b => !p b) else 0) + pairsBefore p w

/-- The exchange of two neighboring letters of different kinds changes the number of pairs by one. -/
theorem pairsBefore_exchange (p : ℕ → Bool) {a b c d : ℕ} (ha : p a = true) (hb : p b = false)
    (hc : p c = false) (hd : p d = true) (x y : List ℕ) :
    pairsBefore p (x ++ [a, b] ++ y) = pairsBefore p (x ++ [c, d] ++ y) + 1 := by
  induction x with
  | nil =>
    simp [pairsBefore, ha, hb, hc, hd]
    omega
  | cons e x ih =>
    have same : (x ++ [a, b] ++ y).countP (fun b => !p b) = (x ++ [c, d] ++ y).countP (fun b => !p b) := by
      simp [List.countP_append, ha, hb, hc, hd]
    simp only [List.cons_append, pairsBefore, ih, same]
    omega

/-- A system terminates if each rule replaces a letter with `p` and a letter without `p` by a letter without
`p` and a letter with `p`. -/
theorem terminates_of_exchange (p : ℕ → Bool) {R : List ℕ → List ℕ → Prop}
    (h : ∀ l r, R l r → ∃ a b c d, l = [a, b] ∧ r = [c, d] ∧ p a = true ∧ p b = false ∧ p c = false ∧
      p d = true) : Terminates R := by
  have dec : ∀ u v, Step R u v → pairsBefore p u = pairsBefore p v + 1 := by
    rintro _ _ ⟨rule, x, y⟩
    obtain ⟨a, b, c, d, rfl, rfl, ha, hb, hc, hd⟩ := h _ _ rule
    exact pairsBefore_exchange p ha hb hc hd x y
  rintro ⟨f, hf⟩
  have key : ∀ n, pairsBefore p (f n) + n = pairsBefore p (f 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have := dec _ _ (hf n)
      omega
  have := key (pairsBefore p (f 0) + 1)
  omega

/-- The rules of a list of tiles terminate. -/
theorem terminates_tileRules (L : List (ℕ × ℕ × ℕ × ℕ)) : Terminates (pairSystem (tileRules L)) := by
  refine terminates_of_exchange (fun n => n % 2 == 0) ?_
  rintro _ _ ⟨p, hp, rfl, rfl⟩
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
  exact ⟨_, _, _, _, rfl, rfl, by simp, by simp, by simp, by simp⟩

/-- The inverse rules of a list of tiles terminate. -/
theorem terminates_inverse_tileRules (L : List (ℕ × ℕ × ℕ × ℕ)) :
    Terminates (inverse (pairSystem (tileRules L))) := by
  refine terminates_of_exchange (fun n => n % 2 == 1) ?_
  rintro _ _ ⟨p, hp, rfl, rfl⟩
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
  exact ⟨_, _, _, _, rfl, rfl, by simp, by simp, by simp, by simp⟩

/-- No algorithm decides match-boundedness for the terminating systems with two letters on each side of each
rule. -/
theorem matchBounded_undecidableOn_two (berger : ¬ ComputablePred TilesPlane) :
    UndecidableOn (fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) => Terminates (pairSystem R))
      (fun R => MatchBounded (pairSystem R)) := by
  rintro ⟨f, hf, h⟩
  have test : ComputablePred fun L => ¬ TilesPlane L :=
    computablePred_of_partrec (hf.comp primrec_tileRules.to_comp) fun L => by
      obtain ⟨b, hb, e⟩ := h _ (terminates_tileRules L)
      exact ⟨b, hb, e.trans (matchBounded_tileRules L)⟩
  have tiles := test.not
  simp only [not_not] at tiles
  exact berger tiles

/-- Without overlaps, two steps from one word give the same word or have a common next word. -/
theorem diamond_of_noOverlaps {R : List ((ℕ × ℕ) × (ℕ × ℕ))} (h : NoOverlaps (pairSystem R)) {u v w : List ℕ}
    (hv : Step (pairSystem R) u v) (hw : Step (pairSystem R) u w) :
    v = w ∨ ∃ t, Step (pairSystem R) v t ∧ Step (pairSystem R) w t := by
  -- The step further to the left comes first.
  have ordered : ∀ l r l' r' x y z y', pairSystem R l r → pairSystem R l' r' →
      l ++ y = z ++ (l' ++ y') → x ++ r ++ y = x ++ z ++ r' ++ y' ∨
        ∃ t, Step (pairSystem R) (x ++ r ++ y) t ∧ Step (pairSystem R) (x ++ z ++ r' ++ y') t := by
    intro l r l' r' x y z y' hl hl' e
    obtain ⟨p, hp, rfl, rfl⟩ := id hl
    obtain ⟨q, hq, rfl, rfl⟩ := id hl'
    match z, e with
    | [], e =>
      -- Both steps are at the same place.
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨e1, e2, rfl⟩ := e
      have s := (h.factor _ _ _ _ hl hl' (by rw [e1, e2])).2
      rw [s]
      simp
    | [a], e =>
      -- The two left sides have one letter in common.
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      have s := h.proper _ _ _ _ [p.1.1] [p.1.2] [q.1.2] hl hl' rfl (by rw [e.2.1]; rfl) (by simp) (by simp)
      simp at s
    | a :: b :: z, e =>
      -- The two left sides are disjoint.
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      refine Or.inr ⟨x ++ [p.2.1, p.2.2] ++ z ++ [q.2.1, q.2.2] ++ y', ?_, ?_⟩
      · simpa [List.append_assoc] using Step.mk hl' (x ++ [p.2.1, p.2.2] ++ z) y'
      · simpa [List.append_assoc] using Step.mk hl x (z ++ [q.2.1, q.2.2] ++ y')
  obtain ⟨l, r, hl, x, y, rfl, rfl⟩ : ∃ l r, pairSystem R l r ∧ ∃ x y, u = x ++ l ++ y ∧ v = x ++ r ++ y := by
    obtain ⟨rule, x, y⟩ := hv
    exact ⟨_, _, rule, x, y, rfl, rfl⟩
  obtain ⟨l', r', hl', x', y', e, rfl⟩ : ∃ l' r', pairSystem R l' r' ∧ ∃ x' y', x ++ l ++ y = x' ++ l' ++ y' ∧
      w = x' ++ r' ++ y' := by
    generalize x ++ l ++ y = u at hw
    obtain ⟨rule, x, y⟩ := hw
    exact ⟨_, _, rule, x, y, rfl, rfl⟩
  rw [List.append_assoc, List.append_assoc, List.append_eq_append_iff] at e
  rcases e with ⟨z, rfl, e⟩ | ⟨z, rfl, e⟩
  · exact ordered l r l' r' x y z y' hl hl' e
  · rcases ordered l' r' l r x' y' z y hl' hl e with e | ⟨t, h1, h2⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨t, h2, h1⟩

/-- A system without overlaps with two letters on each side of each rule is confluent. -/
theorem confluent_of_noOverlaps (R : List ((ℕ × ℕ) × (ℕ × ℕ))) (h : NoOverlaps (pairSystem R)) :
    Confluent (pairSystem R) := by
  intro u v w hv hw
  refine church_rosser (fun a b c hb hc => ?_) hv hw
  rcases diamond_of_noOverlaps h hb hc with rfl | ⟨t, h1, h2⟩
  · exact ⟨b, ReflGen.refl, ReflTransGen.refl⟩
  · exact ⟨t, ReflGen.single h1, ReflTransGen.single h2⟩

/-- A system with two letters on each left side has no overlaps if no last letter of a left side is the first
letter of a left side and each left side has one right side. -/
theorem noOverlaps_of_pairs {R : List ℕ → List ℕ → Prop} (two : ∀ l r, R l r → ∃ a b, l = [a, b])
    (differ : ∀ a b c r r', R [a, b] r → R [b, c] r' → False)
    (same : ∀ l r r', R l r → R l r' → r = r') : NoOverlaps R := by
  constructor
  · intro l r l' r' x y z hl hl' e e' hx hz
    obtain ⟨a, b, rfl⟩ := two l r hl
    obtain ⟨c, d, rfl⟩ := two l' r' hl'
    match x, y, z, e, e', hx, hz with
    | _, [], _, _, _, _, _ => rfl
    | [], _ :: _, _, _, _, hx, _ => exact absurd rfl hx
    | _, _ :: _, [], _, _, _, hz => exact absurd rfl hz
    | _ :: x, k :: y, _ :: z, e, e', _, _ =>
      have n := congrArg List.length e
      have n' := congrArg List.length e'
      simp only [List.length_cons, List.length_nil, List.length_append] at n n'
      obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain rfl : y = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e e'
      obtain ⟨-, rfl⟩ := e
      obtain ⟨rfl, -⟩ := e'
      exact (differ _ _ _ _ _ hl hl').elim
  · intro l r l' r' hl hl' e
    have n : l.length = l'.length := by
      obtain ⟨a, b, rfl⟩ := two l r hl
      obtain ⟨c, d, rfl⟩ := two l' r' hl'
      rfl
    obtain rfl := e.eq_of_length n
    exact ⟨rfl, same _ _ _ hl hl'⟩

theorem noOverlaps_tileRules {L : List (ℕ × ℕ × ℕ × ℕ)} (h : FourWayDeterministic L) :
    NoOverlaps (pairSystem (tileRules L)) := by
  refine noOverlaps_of_pairs ?_ ?_ ?_
  · rintro _ _ ⟨p, -, rfl, -⟩
    exact ⟨_, _, rfl⟩
  · rintro a b c _ _ ⟨p, hp, e, -⟩ ⟨q, hq, e', -⟩
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hq
    simp only [List.cons.injEq, and_true] at e e'
    omega
  · rintro _ _ _ ⟨p, hp, rfl, rfl⟩ ⟨q, hq, e, rfl⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    simp only [List.cons.injEq, and_true] at e
    rw [h s hs t ht (Or.inl ⟨by omega, by omega⟩)]

theorem noOverlaps_inverse_tileRules {L : List (ℕ × ℕ × ℕ × ℕ)} (h : FourWayDeterministic L) :
    NoOverlaps (inverse (pairSystem (tileRules L))) := by
  refine noOverlaps_of_pairs ?_ ?_ ?_
  · rintro _ _ ⟨p, -, -, rfl⟩
    exact ⟨_, _, rfl⟩
  · rintro a b c _ _ ⟨p, hp, -, e⟩ ⟨q, hq, -, e'⟩
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hq
    simp only [List.cons.injEq, and_true] at e e'
    omega
  · rintro _ _ _ ⟨p, hp, rfl, rfl⟩ ⟨q, hq, rfl, e⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    simp only [List.cons.injEq, and_true] at e
    rw [h s hs t ht (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]

/-- The inverse of a system with two letters on each side of each rule is a system of the same kind. -/
theorem inverse_pairSystem (R : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    inverse (pairSystem R) = pairSystem (R.map Prod.swap) := by
  have e := inverse_pairSystem_swap (R.map Prod.swap)
  rwa [List.map_map, Prod.swap_swap_eq, List.map_id] at e

/-- Match-boundedness is undecidable for the systems with two letters on each side of each rule such that the
system and its inverse terminate, are confluent and have no overlaps. The hypothesis is the theorem of
Lukkarila: no algorithm decides for a deterministic list of tiles if it tiles the plane. -/
theorem matchBounded_undecidableOn_noOverlaps (lukkarila : UndecidableOn FourWayDeterministic TilesPlane) :
    UndecidableOn (fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) =>
        (Terminates (pairSystem R) ∧ Confluent (pairSystem R) ∧ NoOverlaps (pairSystem R)) ∧
          Terminates (inverse (pairSystem R)) ∧ Confluent (inverse (pairSystem R)) ∧
            NoOverlaps (inverse (pairSystem R)))
      (fun R => MatchBounded (pairSystem R)) := by
  rintro ⟨f, hf, h⟩
  have test : Partrec fun L => (f (tileRules L)).map fun b => !b :=
    (hf.comp primrec_tileRules.to_comp).map (Primrec.not.to_comp.comp Computable.snd).to₂
  refine lukkarila ⟨_, test, fun L hL => ?_⟩
  have n1 := noOverlaps_tileRules hL
  have n2 := noOverlaps_inverse_tileRules hL
  have c2 : Confluent (inverse (pairSystem (tileRules L))) := by
    rw [inverse_pairSystem] at n2 ⊢
    exact confluent_of_noOverlaps _ n2
  obtain ⟨b, hb, e⟩ :=
    h _ ⟨⟨terminates_tileRules L, confluent_of_noOverlaps _ n1, n1⟩, terminates_inverse_tileRules L, c2, n2⟩
  refine ⟨!b, Part.mem_map _ hb, ?_⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true, e.trans (matchBounded_tileRules L), not_not]

end ObservationBoundary.Meta.MatchBounds
