/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatchBounds.LetterLevels

set_option autoImplicit false

namespace ObservationBoundary.Meta.MatchBounds
open Relation
variable {α : Type*}

/-!
# Right sides of forward closures

Match-boundedness for the right sides of forward closures, and for the system with an end letter, is
undecidable.
-/

/-- The right sides of forward closures of a system. -/
inductive RFC (R : List α → List α → Prop) : List α → Prop
  | rule {l r : List α} (h : R l r) : RFC R r
  | inside {l r : List α} (h : R l r) (x y : List α) (m : RFC R (x ++ l ++ y)) : RFC R (x ++ r ++ y)
  | extend {l₁ l₂ r : List α} (h : R (l₁ ++ l₂) r) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) (x : List α)
      (m : RFC R (x ++ l₁)) : RFC R (x ++ r)

/-- Match-boundedness for the start words in `S`. -/
def MatchBoundedOn (R : List α → List α → Prop) (S : Set (List α)) : Prop :=
  ∃ c, ∀ w ∈ S, ∀ v : HWord α, ReflTransGen (MStep R) (start w) v → ∀ a ∈ v, a.2 ≤ c

/-- The system with two new letters `p`, `a` and the rules `p a → x p` for all old letters `x`. The letter `p`
is `none`, the letter `a` is `some none`, and an old letter `x` is `some (some x)`. -/
inductive Extended (R : List α → List α → Prop) : List (Option (Option α)) → List (Option (Option α)) → Prop
  | old {l r : List α} (h : R l r) :
      Extended R (l.map fun x => some (some x)) (r.map fun x => some (some x))
  | new (x : α) : Extended R [none, some none] [some (some x), none]

/-- The system with an end letter `none`. A left side may be cut off at the end of the word. -/
inductive Marked (R : List α → List α → Prop) : List (Option α) → List (Option α) → Prop
  | old {l r : List α} (h : R l r) : Marked R (l.map some) (r.map some)
  | cut {l₁ l₂ r : List α} (h : R (l₁ ++ l₂) r) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
      Marked R (l₁.map some ++ [none]) (r.map some)

/-- The start words of the marked system: a right side and some end letters. -/
def markedStarts (R : List α → List α → Prop) : Set (List (Option α)) :=
  {w | ∃ l r k, R l r ∧ w = r.map some ++ List.replicate k none}

/-! ### A larger start never leads to smaller heights -/

/-- The words `u` and `u'` have the same letters, and each height of `u` exceeds the height at the same
position of `u'` by at most `d`. -/
def Above (d : ℕ) (u u' : HWord α) : Prop :=
  List.Forall₂ (fun z z' => z.1 = z'.1 ∧ z.2 ≤ z'.2 + d) u u'

theorem Above.map_fst {d : ℕ} {u u' : HWord α} (h : Above d u u') : u.map Prod.fst = u'.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons hz _ ih => simp [hz.1, ih]

theorem Above.split {d : ℕ} {x y w : HWord α} (h : Above d (x ++ y) w) :
    ∃ x' y', w = x' ++ y' ∧ Above d x x' ∧ Above d y y' := by
  induction x generalizing w with
  | nil => exact ⟨[], w, rfl, List.Forall₂.nil, h⟩
  | cons z x ih =>
    rw [List.cons_append] at h
    cases h with
    | cons hz h =>
      obtain ⟨x', y', rfl, hx, hy⟩ := ih h
      exact ⟨_ :: x', y', rfl, List.Forall₂.cons hz hx, hy⟩

theorem Above.exists_le {d : ℕ} {u u' : HWord α} (h : Above d u u') : ∀ z' ∈ u', ∃ z ∈ u, z.2 ≤ z'.2 + d := by
  induction h with
  | nil => simp
  | cons hz _ ih =>
    intro z' hz'
    rcases List.mem_cons.1 hz' with rfl | hz'
    · exact ⟨_, List.mem_cons_self, hz.2⟩
    · obtain ⟨z, hz, le⟩ := ih z' hz'
      exact ⟨z, List.mem_cons_of_mem _ hz, le⟩

theorem Above.bound {d c : ℕ} {u u' : HWord α} (h : Above d u u') :
    (∀ z ∈ u', z.2 ≤ c) → ∀ z ∈ u, z.2 ≤ c + d := by
  induction h with
  | nil => simp
  | cons hz _ ih =>
    intro hc z' hz'
    rcases List.mem_cons.1 hz' with rfl | hz'
    · exact hz.2.trans (Nat.add_le_add_right (hc _ List.mem_cons_self) _)
    · exact ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)) z' hz'

theorem Above.step {R : List α → List α → Prop} {d : ℕ} {u u' v : HWord α} (h : Above d u u')
    (st : MStep R u v) : ∃ v', MStep R u' v' ∧ Above d v v' := by
  obtain ⟨rule, x, s, y, letters, m, mem, least⟩ := st
  rename_i l r
  obtain ⟨w, y', rfl, hw, hy⟩ := Above.split h
  obtain ⟨x', s', rfl, hx, hs⟩ := Above.split hw
  have hl : s'.map Prod.fst = l := by rw [← hs.map_fst, letters]
  have hne : s'.map Prod.snd ≠ [] := by
    intro e
    have e' : s' = [] := by simpa using e
    rw [e'] at hs
    have : s = [] := List.forall₂_nil_right_iff.1 hs
    simp [this] at mem
  obtain ⟨m', mem', least'⟩ := exists_least _ hne
  have hm : m ≤ m' + d := by
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 mem'
    obtain ⟨z, hz, le⟩ := hs.exists_le z' hz'
    exact (least z.2 (List.mem_map_of_mem hz)).trans le
  refine ⟨_, MStep.mk rule x' s' y' hl m' mem' least', List.rel_append (List.rel_append hx ?_) hy⟩
  refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a _ => ?_))
  exact ⟨rfl, show m + 1 ≤ m' + 1 + d by omega⟩

theorem Above.reach {R : List α → List α → Prop} {d : ℕ} {u u' v : HWord α} (h : Above d u u')
    (st : ReflTransGen (MStep R) u v) : ∃ v', ReflTransGen (MStep R) u' v' ∧ Above d v v' := by
  induction st with
  | refl => exact ⟨u', ReflTransGen.refl, h⟩
  | tail _h st ih =>
    obtain ⟨b', hb, ab⟩ := ih
    obtain ⟨v', sv, av⟩ := ab.step st
    exact ⟨v', hb.tail sv, av⟩

theorem above_start {d : ℕ} (w : HWord α) (h : ∀ z ∈ w, z.2 ≤ d) : Above d w (start (w.map Prod.fst)) := by
  rw [start, List.map_map]
  refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun z hz => ⟨rfl, ?_⟩)
  exact (h z hz).trans_eq (Nat.zero_add d).symm

theorem start_above (w : HWord α) : Above 0 (start (w.map Prod.fst)) w := by
  rw [start, List.map_map]
  exact List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun z _ => ⟨rfl, Nat.zero_le _⟩)

/-! ### Derivations split at letters that no rule uses -/

/-- A factorization around a letter that does not occur in the middle part. -/
theorem split_around {γ : Type*} {x y p s q : List γ} {z : γ} (h : p ++ s ++ q = x ++ z :: y) (hz : z ∉ s) :
    (∃ t, p = x ++ z :: t ∧ y = t ++ s ++ q) ∨ (∃ t, x = p ++ s ++ t ∧ q = t ++ z :: y) := by
  rw [List.append_assoc] at h
  rcases List.append_eq_append_iff.1 h with ⟨b, rfl, h'⟩ | ⟨b, rfl, h'⟩
  · rcases List.append_eq_append_iff.1 h' with ⟨e, rfl, rfl⟩ | ⟨e, rfl, h''⟩
    · exact Or.inr ⟨e, by simp, rfl⟩
    · cases e with
      | nil => exact Or.inr ⟨[], by simp, by simpa using h''.symm⟩
      | cons c e =>
        obtain ⟨rfl, -⟩ := List.cons.inj h''
        exact absurd (by simp) hz
  · cases b with
    | nil =>
      cases s with
      | nil => exact Or.inr ⟨[], by simp, by simpa using h'.symm⟩
      | cons c s =>
        obtain ⟨rfl, -⟩ := List.cons.inj h'
        exact absurd List.mem_cons_self hz
    | cons c b =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h'
      exact Or.inl ⟨b, rfl, by simp⟩

/-- A derivation splits at a letter that no left side contains. -/
theorem reach_split {R : List α → List α → Prop} {z : α × ℕ} (hz : ∀ l r, R l r → z.1 ∉ l)
    {x y v : HWord α} (h : ReflTransGen (MStep R) (x ++ z :: y) v) :
    ∃ x' y', v = x' ++ z :: y' ∧ ReflTransGen (MStep R) x x' ∧ ReflTransGen (MStep R) y y' := by
  induction h with
  | refl => exact ⟨x, y, rfl, ReflTransGen.refl, ReflTransGen.refl⟩
  | tail _h st ih =>
    obtain ⟨x', y', rfl, hx, hy⟩ := ih
    generalize hb : x' ++ z :: y' = b at st
    obtain ⟨rule, p, s, q, letters, m, mem, least⟩ := st
    rename_i l r
    have hn : z ∉ s := fun hm => hz l r rule (letters ▸ List.mem_map_of_mem hm)
    rcases split_around hb.symm hn with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
    · exact ⟨x', t ++ r.map (fun a => (a, m + 1)) ++ q, by simp, hx,
        hy.tail (MStep.mk rule t s q letters m mem least)⟩
    · exact ⟨p ++ r.map (fun a => (a, m + 1)) ++ t, y', by simp,
        hx.tail (MStep.mk rule p s t letters m mem least), hy⟩

/-- A derivation splits at a letter that no right side contains. -/
theorem reach_split_back {R : List α → List α → Prop} {z : α × ℕ} (hz : ∀ l r, R l r → z.1 ∉ r)
    {w x y : HWord α} (h : ReflTransGen (MStep R) w (x ++ z :: y)) :
    ∃ x0 y0, w = x0 ++ z :: y0 ∧ ReflTransGen (MStep R) x0 x ∧ ReflTransGen (MStep R) y0 y := by
  generalize hv : x ++ z :: y = v at h
  induction h generalizing x y with
  | refl => exact ⟨x, y, hv.symm, ReflTransGen.refl, ReflTransGen.refl⟩
  | tail _h st ih =>
    obtain ⟨rule, p, s, q, letters, m, mem, least⟩ := st
    rename_i l r
    have hn : z ∉ r.map fun a => (a, m + 1) := by
      intro hm
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
      exact hz l r rule ha
    rcases split_around hv.symm hn with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
    · obtain ⟨x0, y0, e, hx, hy⟩ := ih (x := x) (y := t ++ s ++ q) (by simp)
      exact ⟨x0, y0, e, hx, hy.tail (MStep.mk rule t s q letters m mem least)⟩
    · obtain ⟨x0, y0, e, hx, hy⟩ := ih (x := p ++ s ++ t) (y := y) (by simp)
      exact ⟨x0, y0, e, hx.tail (MStep.mk rule p s t letters m mem least), hy⟩

/-- A bound for the words over the letters of the left sides is a match bound. -/
theorem matchBoundedBy_of_letters {R : List α → List α → Prop} {P : α → Prop}
    (hP : ∀ l r, R l r → ∀ a ∈ l, P a) {c : ℕ}
    (h : ∀ w : List α, (∀ a ∈ w, P a) → ∀ v, ReflTransGen (MStep R) (start w) v → ∀ z ∈ v, z.2 ≤ c) :
    MatchBoundedBy R c := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro v hv z hz
    by_cases hw : ∀ a ∈ w, P a
    · exact h w hw v hv z hz
    · push_neg at hw
      obtain ⟨a, ha, hna⟩ := hw
      obtain ⟨w1, w2, rfl⟩ := List.append_of_mem ha
      have e : start (w1 ++ a :: w2) = start w1 ++ (a, 0) :: start w2 := by simp [start]
      rw [e] at hv
      obtain ⟨v1, v2, rfl, h1, h2⟩ :=
        reach_split (z := (a, 0)) (fun l r rule hm => hna (hP l r rule a hm)) hv
      simp only [List.length_append, List.length_cons] at hn
      rcases List.mem_append.1 hz with hz | hz
      · exact ih w1.length (by omega) w1 rfl v1 h1 z hz
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact Nat.zero_le _
        · exact ih w2.length (by omega) w2 rfl v2 h2 z hz

/-! ### The rules `p a → x p` -/

/-- The rules of `R` over the alphabet with one more letter. -/
def someRules (R : List α → List α → Prop) : List (Option α) → List (Option α) → Prop :=
  fun l r => ∃ l' r', R l' r' ∧ l = l'.map some ∧ r = r'.map some

theorem matchBoundedBy_someRules {R : List α → List α → Prop} {c : ℕ} (h : MatchBoundedBy R c) :
    MatchBoundedBy (someRules R) c := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨d⟩⟩
  · intro w v hv z hz
    rcases hv.cases_tail with rfl | ⟨b, -, st⟩
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
      exact Nat.zero_le _
    · obtain ⟨rule, x, u, y, letters, m, mem, least⟩ := st
      obtain ⟨l', r', -, rfl, -⟩ := rule
      cases l' with
      | nil =>
        have : u = [] := by simpa using letters
        simp [this] at mem
      | cons a _ => exact isEmptyElim a
  · refine MatchBoundedBy.of_map (fun o => o.getD d) ?_ h
    rintro _ _ ⟨l, r, rule, rfl, rfl⟩
    simpa [List.map_map, Function.comp_def] using rule

/-- The rules `p a → x p` raise a match bound by at most one. Here `ι` embeds the old letters, and `σ`
reads an old letter and gives `none` for the other letters. The letter `a` keeps the height zero, and
each word of a derivation, read with `σ`, is reachable with the rules of `R` from a word of heights at
most one. -/
theorem matchBoundedBy_of_new_rules {β : Type*} {R : List α → List α → Prop} {T : List β → List β → Prop}
    (ι : α → β) (σ : β → Option α) (p a : β) (hι : ∀ x, σ (ι x) = some x) (hp : σ p = none)
    (ha : σ a = none) (hpa : p ≠ a)
    (hT : ∀ l r, T l r → (∃ l' r', R l' r' ∧ l = l'.map ι ∧ r = r'.map ι) ∨ ∃ x, l = [p, a] ∧ r = [ι x, p])
    {c : ℕ} (h : MatchBoundedBy R c) : MatchBoundedBy T (c + 1) := by
  intro w v hv
  have inv : (∀ z ∈ v, z.1 = a → z.2 = 0) ∧ ∃ w0 : HWord (Option α), (∀ z ∈ w0, z.2 ≤ 1) ∧
      ReflTransGen (MStep (someRules R)) w0 (v.map (Prod.map σ id)) := by
    induction hv with
    | refl =>
      have h0 : ∀ z ∈ start w, z.2 = 0 := by
        intro z hz
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
        rfl
      refine ⟨fun z hz _ => h0 z hz, _, fun z hz => ?_, ReflTransGen.refl⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      simp [h0 y hy]
    | tail _h st ih =>
      obtain ⟨zero, w0, h1, hw⟩ := ih
      obtain ⟨rule, x, u, y, letters, m, mem, least⟩ := st
      rename_i l r
      have new_ne : ∀ k, ι k ≠ a := by
        intro k e
        have := congrArg σ e
        rw [hι, ha] at this
        cases this
      rcases hT l r rule with ⟨l', r', rule', rfl, rfl⟩ | ⟨k, rfl, rfl⟩
      · refine ⟨fun z hz => ?_, w0, h1, hw.tail ?_⟩
        · rw [List.mem_append, List.mem_append] at hz
          rcases hz with (hz | hz) | hz
          · exact zero z (by simp [hz])
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
            obtain ⟨b', -, rfl⟩ := List.mem_map.1 hb
            exact fun e => absurd e (new_ne b')
          · exact zero z (by simp [hz])
        · have e : ((r'.map ι).map fun b => (b, m + 1)).map (Prod.map σ id) =
              (r'.map some).map fun b => (b, m + 1) := by
            simp [List.map_map, Function.comp_def, hι]
          have hs : (u.map (Prod.map σ id)).map Prod.snd = u.map Prod.snd := by
            simp [List.map_map, Function.comp_def]
          rw [List.map_append, List.map_append, List.map_append, List.map_append, e]
          refine MStep.mk ⟨l', r', rule', rfl, rfl⟩ _ _ _ ?_ m (hs ▸ mem) (hs ▸ least)
          have : (u.map (Prod.map σ id)).map Prod.fst = (u.map Prod.fst).map σ := by
            simp [List.map_map, Function.comp_def]
          rw [this, letters]
          simp [List.map_map, Function.comp_def, hι]
      · obtain ⟨h₁, h₂, rfl⟩ : ∃ h₁ h₂, u = [(p, h₁), (a, h₂)] := by
          match u, letters with
          | [(c1, h₁), (c2, h₂)], e =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
            exact ⟨h₁, h₂, by rw [e.1, e.2]⟩
        obtain rfl : h₂ = 0 := zero (a, h₂) (by simp) rfl
        obtain rfl : m = 0 := Nat.le_zero.1 (least 0 (by simp))
        refine ⟨fun z hz => ?_, ?_⟩
        · rw [List.mem_append, List.mem_append] at hz
          rcases hz with (hz | hz) | hz
          · exact zero z (by simp [hz])
          · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl
            · exact fun e => absurd e (new_ne k)
            · exact fun e => absurd e hpa
          · exact zero z (by simp [hz])
        · have hs : ∀ l0 r0, someRules R l0 r0 → (none : Option α) ∉ r0 := by
            rintro _ _ ⟨_, r0, -, -, rfl⟩ hm
            simp at hm
          have e : (x ++ [(p, h₁), (a, 0)] ++ y).map (Prod.map σ id) =
              x.map (Prod.map σ id) ++ (none, h₁) :: (none, 0) :: y.map (Prod.map σ id) := by
            simp [hp, ha]
          rw [e] at hw
          obtain ⟨x0, w1, rfl, hx, hw1⟩ := reach_split_back (z := (none, h₁)) hs hw
          obtain ⟨x1, y0, rfl, -, hy⟩ := reach_split_back (z := (none, 0)) (x := []) hs hw1
          refine ⟨x0 ++ ([(some k, 1), (none, 1)] ++ y0), fun z hz => ?_, ?_⟩
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with hz | (rfl | rfl) | hz
            · exact h1 z (by simp [hz])
            · exact le_refl _
            · exact le_refl _
            · exact h1 z (by simp [hz])
          · have e' : (x ++ [ι k, p].map (fun b => (b, 0 + 1)) ++ y).map (Prod.map σ id) =
                x.map (Prod.map σ id) ++ ([(some k, 1), (none, 1)] ++ y.map (Prod.map σ id)) := by
              simp [hι, hp]
            rw [e']
            have hy' := reach_context hy [(some k, 1), (none, 1)] []
            rw [List.append_nil, List.append_nil] at hy'
            exact reach_append hx hy'
  obtain ⟨-, w0, h1, hw⟩ := inv
  obtain ⟨v', hv', above⟩ := (above_start w0 h1).reach hw
  intro z hz
  exact above.bound (matchBoundedBy_someRules h _ _ hv') _ (List.mem_map_of_mem (f := Prod.map σ id) hz)

/-! ### Forward closures and the end letter give all words -/

theorem MStep.source_ne_nil {R : List α → List α → Prop} {u v : HWord α} (st : MStep R u v) : u ≠ [] := by
  obtain ⟨rule, x, s, y, letters, m, mem, least⟩ := st
  intro h
  simp only [List.append_eq_nil_iff] at h
  rw [h.1.2] at mem
  simp at mem

theorem eq_nil_of_reach_nil {R : List α → List α → Prop} {v : HWord α}
    (h : ReflTransGen (MStep R) (start []) v) : v = [] := by
  rcases h.cases_head with h | ⟨b, st, -⟩
  · exact h.symm
  · exact absurd rfl st.source_ne_nil

/-- With the rules `p a → x p` the right sides of forward closures contain `u p` for all nonempty words `u`
over the old letters. -/
theorem rfc_word {β : Type*} {T : List β → List β → Prop} {ι : α → β} {p a : β} {P : α → Prop}
    (hnew : ∀ x, P x → T [p, a] [ι x, p]) (u : List α) :
    u ≠ [] → (∀ x ∈ u, P x) → RFC T (u.map ι ++ [p]) := by
  induction u using List.reverseRecOn with
  | nil => intro h; exact absurd rfl h
  | append_singleton u x ih =>
    intro _ hu
    have rule := hnew x (hu x (by simp))
    rcases eq_or_ne u [] with rfl | hne
    · exact RFC.rule rule
    · have := RFC.extend (l₁ := [p]) (l₂ := [a]) rule (by simp) (by simp) (u.map ι)
        (ih hne fun y hy => hu y (by simp [hy]))
      simpa using this

/-- A bound for the right sides of forward closures of the larger system is a bound for the words of `R`. -/
theorem bound_of_rfc {β : Type*} {R : List α → List α → Prop} {T : List β → List β → Prop} {ι : α → β}
    {p a : β} {P : α → Prop} (hold : ∀ l r, R l r → T (l.map ι) (r.map ι))
    (hnew : ∀ x, P x → T [p, a] [ι x, p]) {c : ℕ}
    (h : ∀ w ∈ {w | RFC T w}, ∀ v : HWord β, ReflTransGen (MStep T) (start w) v → ∀ z ∈ v, z.2 ≤ c)
    (w : List α) (hw : ∀ x ∈ w, P x) (v : HWord α) (hv : ReflTransGen (MStep R) (start w) v) :
    ∀ z ∈ v, z.2 ≤ c := by
  intro z hz
  rcases eq_or_ne w [] with rfl | hne
  · simp [eq_nil_of_reach_nil hv] at hz
  · have key := ReflTransGen.lift (List.map (Prod.map ι id)) (fun _ _ st => MStep.map ι hold st) hv
    have e : (start w).map (Prod.map ι id) = start (w.map ι) := by
      simp [start, List.map_map, Function.comp_def]
    rw [e] at key
    have big := reach_context key [] [(p, 0)]
    rw [List.nil_append, List.nil_append,
      show start (w.map ι) ++ [(p, 0)] = start (w.map ι ++ [p]) by simp [start]] at big
    exact h _ (rfc_word hnew w hne hw) _ big (Prod.map ι id z)
      (List.mem_append_left _ (List.mem_map_of_mem hz))

/-- The cut rules lead from `s p # ⋯ #` to a word `s u p`. -/
theorem reach_marked_word {β : Type*} {T : List β → List β → Prop} {ι : α → β} {p a : β} {P : α → Prop}
    (hnew : ∀ x, P x → T [p, a] [ι x, p]) :
    ∀ u : List α, (∀ x ∈ u, P x) → ∀ (s : HWord (Option β)) (h : ℕ),
      ∃ t : HWord (Option β), t.map Prod.fst = (u.map ι ++ [p]).map some ∧
        ReflTransGen (MStep (Marked T)) (s ++ (some p, h) :: start (List.replicate u.length none)) (s ++ t)
  | [], _, s, h => ⟨[(some p, h)], rfl, ReflTransGen.refl⟩
  | x :: u, hu, s, h => by
    have rule : Marked T [some p, none] [some (ι x), some p] :=
      Marked.cut (l₁ := [p]) (l₂ := [a]) (hnew x (hu x List.mem_cons_self)) (by simp) (by simp)
    have st := MStep.mk rule s [(some p, h), (none, 0)] (start (List.replicate u.length none)) rfl 0
      (by simp) (by simp)
    obtain ⟨t, ht, reach⟩ := reach_marked_word hnew u (fun y hy => hu y (List.mem_cons_of_mem _ hy))
      (s ++ [(some (ι x), 1)]) 1
    refine ⟨(some (ι x), 1) :: t, by simp [ht], ReflTransGen.head (b := s ++ [(some (ι x), 1)] ++
      (some p, 1) :: start (List.replicate u.length none)) ?_ (by simpa using reach)⟩
    simpa [start, List.replicate_succ] using st

/-- A bound for the start words of the marked larger system is a bound for the words of `R`. -/
theorem bound_of_marked {β : Type*} {R : List α → List α → Prop} {T : List β → List β → Prop} {ι : α → β}
    {p a : β} {P : α → Prop} (hold : ∀ l r, R l r → T (l.map ι) (r.map ι))
    (hnew : ∀ x, P x → T [p, a] [ι x, p]) {c : ℕ}
    (h : ∀ w ∈ markedStarts T, ∀ v : HWord (Option β), ReflTransGen (MStep (Marked T)) (start w) v →
      ∀ z ∈ v, z.2 ≤ c)
    (w : List α) (hw : ∀ x ∈ w, P x) (v : HWord α) (hv : ReflTransGen (MStep R) (start w) v) :
    ∀ z ∈ v, z.2 ≤ c := by
  intro z hz
  cases w with
  | nil => simp [eq_nil_of_reach_nil hv] at hz
  | cons x u =>
    have px := hw x List.mem_cons_self
    obtain ⟨t, ht, reach⟩ := reach_marked_word hnew u (fun y hy => hw y (List.mem_cons_of_mem _ hy))
      [(some (ι x), 0)] 0
    have mem : [ι x, p].map some ++ List.replicate u.length none ∈ markedStarts T :=
      ⟨_, _, _, hnew x px, rfl⟩
    have e : start ([ι x, p].map some ++ List.replicate u.length none) =
        [(some (ι x), 0)] ++ (some p, 0) :: start (List.replicate u.length none) := by simp [start]
    have hold' : ∀ l r, R l r → Marked T (l.map (some ∘ ι)) (r.map (some ∘ ι)) := by
      intro l r rule
      simpa [List.map_map] using Marked.old (hold l r rule)
    have key := ReflTransGen.lift (List.map (Prod.map (some ∘ ι) id))
      (fun _ _ st => MStep.map (some ∘ ι) hold' st) hv
    have big := reach_context key [] [(some p, 0)]
    rw [List.nil_append, List.nil_append] at big
    have same : (start (x :: u)).map (Prod.map (some ∘ ι) id) ++ [(some p, 0)] =
        start (([(some (ι x), 0)] ++ t).map Prod.fst) := by
      rw [List.map_append, ht]
      simp [start, List.map_map, Function.comp_def]
    rw [same] at big
    obtain ⟨v', hv', above⟩ := (start_above _).reach big
    have bound : ∀ z ∈ v', z.2 ≤ c := h _ mem v' (e ▸ reach.trans hv')
    exact above.bound bound (Prod.map (some ∘ ι) id z)
      (List.mem_append_left _ (List.mem_map_of_mem hz))

/-! ### The end letter does not raise the match bound -/

/-- The word `y` arises from `x` by replacing each end letter of height zero by a word of heights zero. -/
inductive Unmarks : HWord (Option α) → HWord α → Prop
  | nil : Unmarks [] []
  | letter {x y} (b : α) (h : ℕ) (rest : Unmarks x y) : Unmarks ((some b, h) :: x) ((b, h) :: y)
  | mark {x y} (l : List α) (rest : Unmarks x y) : Unmarks ((none, 0) :: x) (start l ++ y)

theorem Unmarks.append {x x' : HWord (Option α)} {y y' : HWord α} (h : Unmarks x y) (h' : Unmarks x' y') :
    Unmarks (x ++ x') (y ++ y') := by
  induction h with
  | nil => exact h'
  | letter b k _ ih => exact Unmarks.letter b k ih
  | mark l _ ih =>
    rw [List.append_assoc]
    exact Unmarks.mark l ih

theorem Unmarks.split (x : HWord (Option α)) : ∀ {x' : HWord (Option α)} {y : HWord α},
    Unmarks (x ++ x') y → ∃ y1 y2, y = y1 ++ y2 ∧ Unmarks x y1 ∧ Unmarks x' y2 := by
  induction x with
  | nil => intro x' y h; exact ⟨[], y, rfl, Unmarks.nil, h⟩
  | cons z x ih =>
    intro x' y h
    rw [List.cons_append] at h
    cases h with
    | letter b k rest =>
      obtain ⟨y1, y2, rfl, h1, h2⟩ := ih rest
      exact ⟨(b, k) :: y1, y2, rfl, Unmarks.letter b k h1, h2⟩
    | mark l rest =>
      obtain ⟨y1, y2, rfl, h1, h2⟩ := ih rest
      exact ⟨start l ++ y1, y2, by simp, Unmarks.mark l h1, h2⟩

theorem Unmarks.map_some (u : HWord α) : Unmarks (u.map (Prod.map some id)) u := by
  induction u with
  | nil => exact Unmarks.nil
  | cons z u ih => exact Unmarks.letter z.1 z.2 ih

theorem Unmarks.eq_of_map_some (u : HWord α) : ∀ {y : HWord α}, Unmarks (u.map (Prod.map some id)) y → y = u := by
  induction u with
  | nil => intro y h; cases h; rfl
  | cons z u ih =>
    intro y h
    cases h with
    | letter b k rest => rw [ih rest]; rfl

theorem Unmarks.zero {x : HWord (Option α)} {y : HWord α} (h : Unmarks x y) :
    (∀ z ∈ x, z.2 = 0) → ∀ z ∈ y, z.2 = 0 := by
  induction h with
  | nil => simp
  | letter b k _ ih =>
    intro hx z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hx (some b, k) List.mem_cons_self
    · exact ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)) z hz
  | mark l _ ih =>
    intro hx z hz
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
      rfl
    · exact ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)) z hz

theorem exists_unmarks (v : HWord (Option α)) : (∀ z ∈ v, z.1 = none → z.2 = 0) →
    ∃ v', Unmarks v v' ∧ ∀ z ∈ v, ∀ b, z.1 = some b → (b, z.2) ∈ v' := by
  induction v with
  | nil => intro _; exact ⟨[], Unmarks.nil, by simp⟩
  | cons z v ih =>
    intro h
    obtain ⟨v', hv', mem⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨o, k⟩ := z
    cases o with
    | none =>
      obtain rfl : k = 0 := h (none, k) List.mem_cons_self rfl
      refine ⟨v', Unmarks.mark [] hv', fun z hz b e => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · cases e
      · exact mem z hz b e
    | some d =>
      refine ⟨(d, k) :: v', Unmarks.letter d k hv', fun z hz b e => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · cases e
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem z hz b e)

theorem exists_map_some (l : List α) : ∀ s : HWord (Option α), s.map Prod.fst = l.map some →
    ∃ s0 : HWord α, s = s0.map (Prod.map some id) ∧ s0.map Prod.fst = l := by
  induction l with
  | nil =>
    intro s h
    exact ⟨[], by simpa using h, rfl⟩
  | cons b l ih =>
    intro s h
    obtain ⟨⟨o, k⟩, s', rfl, hz, hs⟩ := List.map_eq_cons_iff.1 h
    obtain ⟨s0, rfl, h0⟩ := ih s' hs
    obtain rfl : o = some b := hz
    exact ⟨(b, k) :: s0, rfl, by simp [h0]⟩

/-- A step of the marked system is a step of `R` after the replacement of end letters. -/
theorem Unmarks.step {R : List α → List α → Prop} {u v : HWord (Option α)} {v' : HWord α}
    (st : MStep (Marked R) u v) (zero : ∀ z ∈ u, z.1 = none → z.2 = 0) (h : Unmarks v v') :
    ∃ u', Unmarks u u' ∧ MStep R u' v' := by
  obtain ⟨rule, x, s, y, letters, m, mem, least⟩ := st
  cases rule with
  | @old l r rule =>
    obtain ⟨w, y', rfl, hw, hy⟩ := Unmarks.split _ h
    obtain ⟨x', t, rfl, hx, ht⟩ := Unmarks.split _ hw
    have e : (r.map some).map (fun a => (a, m + 1)) = (r.map fun a => (a, m + 1)).map (Prod.map some id) := by
      simp [List.map_map, Function.comp_def]
    rw [e] at ht
    obtain rfl := Unmarks.eq_of_map_some _ ht
    obtain ⟨s0, rfl, hs0⟩ := exists_map_some l s letters
    have hs : (s0.map (Prod.map some id)).map Prod.snd = s0.map Prod.snd := by
      simp [List.map_map, Function.comp_def]
    exact ⟨x' ++ s0 ++ y', (hx.append (Unmarks.map_some s0)).append hy,
      MStep.mk rule x' s0 y' hs0 m (hs ▸ mem) (hs ▸ least)⟩
  | @cut l₁ l₂ r rule h₁ h₂ =>
    obtain ⟨w, y', rfl, hw, hy⟩ := Unmarks.split _ h
    obtain ⟨x', t, rfl, hx, ht⟩ := Unmarks.split _ hw
    have e : (r.map some).map (fun a => (a, m + 1)) = (r.map fun a => (a, m + 1)).map (Prod.map some id) := by
      simp [List.map_map, Function.comp_def]
    rw [e] at ht
    obtain rfl := Unmarks.eq_of_map_some _ ht
    obtain ⟨s1, s2, rfl, e1, e2⟩ := List.map_eq_append_iff.1 letters
    obtain ⟨⟨o, k⟩, rest, rfl, ho, hrest⟩ := List.map_eq_cons_iff.1 e2
    obtain rfl : rest = [] := by simpa using hrest
    obtain rfl : o = none := ho
    obtain rfl : k = 0 := zero (none, k) (by simp) rfl
    obtain rfl : m = 0 := Nat.le_zero.1 (least 0 (by simp))
    obtain ⟨s0, rfl, hs0⟩ := exists_map_some l₁ s1 e1
    have mark : Unmarks [((none : Option α), 0)] (start l₂) := by
      simpa using Unmarks.mark l₂ Unmarks.nil
    refine ⟨x' ++ (s0 ++ start l₂) ++ y', (hx.append ((Unmarks.map_some s0).append mark)).append hy,
      MStep.mk rule x' (s0 ++ start l₂) y' ?_ 0 ?_ (fun _ _ => Nat.zero_le _)⟩
    · simp [hs0, start, List.map_map, Function.comp_def]
    · obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil h₂
      simp [start]

/-- The end letter is never created, so it keeps the height zero. -/
theorem marked_zero {R : List α → List α → Prop} {w : List (Option α)} {v : HWord (Option α)}
    (h : ReflTransGen (MStep (Marked R)) (start w) v) : ∀ z ∈ v, z.1 = none → z.2 = 0 := by
  induction h with
  | refl =>
    intro z hz _
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
    rfl
  | tail _h st ih =>
    obtain ⟨rule, x, u, y, letters, m, mem, least⟩ := st
    intro z hz e
    rw [List.mem_append, List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · exact ih z (by simp [hz]) e
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
      obtain rfl : b = none := e
      cases rule <;> simp at hb
    · exact ih z (by simp [hz]) e

theorem Unmarks.reach {R : List α → List α → Prop} {w : List (Option α)} {v : HWord (Option α)}
    (h : ReflTransGen (MStep (Marked R)) (start w) v) : ∀ v', Unmarks v v' →
    ∃ w', Unmarks (start w) w' ∧ ReflTransGen (MStep R) w' v' := by
  induction h with
  | refl => intro v' hv'; exact ⟨v', hv', ReflTransGen.refl⟩
  | tail hb st ih =>
    intro v' hv'
    obtain ⟨b', hb', s⟩ := Unmarks.step st (marked_zero hb) hv'
    obtain ⟨w', hw, reach⟩ := ih b' hb'
    exact ⟨w', hw, reach.tail s⟩

/-- A match bound of a system is a match bound of the system with the end letter. -/
theorem matchBoundedBy_marked {R : List α → List α → Prop} {c : ℕ} (h : MatchBoundedBy R c) :
    MatchBoundedBy (Marked R) c := by
  intro w v hv z hz
  have zero := marked_zero hv
  obtain ⟨v', hv', mem⟩ := exists_unmarks v zero
  obtain ⟨w', hw, reach⟩ := Unmarks.reach hv v' hv'
  have hw0 : ∀ z ∈ w', z.2 = 0 := hw.zero fun z hz => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
    rfl
  have e : w' = start (w'.map Prod.fst) := by
    rw [start, List.map_map]
    conv_lhs => rw [← List.map_id w']
    exact List.map_congr_left fun z hz => Prod.ext rfl (hw0 z hz)
  rw [e] at reach
  have bound := h _ _ reach
  obtain ⟨o, k⟩ := z
  cases o with
  | none =>
    obtain rfl : k = 0 := zero _ hz rfl
    exact Nat.zero_le _
  | some b => exact bound _ (mem _ hz b rfl)

theorem matchBounded_extended_iff (R : List α → List α → Prop) :
    MatchBounded (Extended R) ↔ MatchBounded R := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.of_map (fun x => some (some x)) fun _ _ h => Extended.old h⟩
  · rintro ⟨c, hc⟩
    refine ⟨c + 1, matchBoundedBy_of_new_rules (fun x => some (some x)) Option.join none (some none)
      (fun _ => rfl) rfl rfl (by simp) (fun l r h => ?_) hc⟩
    cases h with
    | old h => exact Or.inl ⟨_, _, h, rfl, rfl⟩
    | new x => exact Or.inr ⟨x, rfl, rfl⟩

theorem matchBoundedOn_rfc_iff (R : List α → List α → Prop) :
    MatchBoundedOn (Extended R) {w | RFC (Extended R) w} ↔ MatchBounded R := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun w v hv => bound_of_rfc (T := Extended R) (ι := fun x => some (some x)) (p := none)
      (a := some none) (P := fun _ => True) (fun _ _ h => Extended.old h) (fun x _ => Extended.new x)
      hc w (fun _ _ => trivial) v hv⟩
  · intro h
    obtain ⟨c, hc⟩ := (matchBounded_extended_iff R).2 h
    exact ⟨c, fun w _ v hv => hc w v hv⟩

theorem matchBoundedOn_marked_iff (R : List α → List α → Prop) :
    MatchBoundedOn (Marked (Extended R)) (markedStarts (Extended R)) ↔ MatchBounded R := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun w v hv => bound_of_marked (T := Extended R) (ι := fun x => some (some x)) (p := none)
      (a := some none) (P := fun _ => True) (fun _ _ h => Extended.old h) (fun x _ => Extended.new x)
      hc w (fun _ _ => trivial) v hv⟩
  · intro h
    obtain ⟨c, hc⟩ := (matchBounded_extended_iff R).2 h
    exact ⟨c, fun w _ v hv => matchBoundedBy_marked hc w v hv⟩

/-! ### Finite systems -/

/-- The letters of a finite system with two letters on each side of each rule. -/
def pairLetters (R : List ((ℕ × ℕ) × (ℕ × ℕ))) : List ℕ := R.flatMap fun q => [q.1.1, q.1.2, q.2.1, q.2.2]

/-- The finite form of `Extended`: the letter `p` is `0`, the letter `a` is `1`, an old letter `x` is `x + 2`,
and the rules `p a → x p` are taken for the letters `x` of the system. -/
def extendPairs (R : List ((ℕ × ℕ) × (ℕ × ℕ))) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (R.map fun q => ((q.1.1 + 2, q.1.2 + 2), (q.2.1 + 2, q.2.2 + 2))) ++
    (pairLetters R).map fun x => ((0, 1), (x + 2, 0))

theorem extendPairs_old {R : List ((ℕ × ℕ) × (ℕ × ℕ))} (l r : List ℕ) (h : pairSystem R l r) :
    pairSystem (extendPairs R) (l.map (· + 2)) (r.map (· + 2)) := by
  obtain ⟨q, hq, rfl, rfl⟩ := h
  exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hq), rfl, rfl⟩

theorem extendPairs_new {R : List ((ℕ × ℕ) × (ℕ × ℕ))} (x : ℕ) (h : x ∈ pairLetters R) :
    pairSystem (extendPairs R) [0, 1] [x + 2, 0] :=
  ⟨_, List.mem_append_right _ (List.mem_map_of_mem h), rfl, rfl⟩

theorem mem_pairLetters {R : List ((ℕ × ℕ) × (ℕ × ℕ))} (l r : List ℕ) (h : pairSystem R l r) :
    ∀ a ∈ l, a ∈ pairLetters R := by
  obtain ⟨q, hq, rfl, rfl⟩ := h
  intro a ha
  refine List.mem_flatMap.2 ⟨q, hq, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
  tauto

theorem matchBounded_extendPairs {R : List ((ℕ × ℕ) × (ℕ × ℕ))} (h : MatchBounded (pairSystem R)) :
    MatchBounded (pairSystem (extendPairs R)) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c + 1, matchBoundedBy_of_new_rules (· + 2) (fun n => if n < 2 then none else some (n - 2)) 0 1
    (fun x => by simp) rfl rfl (by simp) ?_ hc⟩
  rintro _ _ ⟨q, hq, rfl, rfl⟩
  rcases List.mem_append.1 hq with hq | hq
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact Or.inl ⟨_, _, ⟨q', hq', rfl, rfl⟩, rfl, rfl⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hq
    exact Or.inr ⟨x, rfl, rfl⟩

theorem matchBoundedOn_rfc_extendPairs (R : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    MatchBoundedOn (pairSystem (extendPairs R)) {w | RFC (pairSystem (extendPairs R)) w} ↔
      MatchBounded (pairSystem R) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, matchBoundedBy_of_letters mem_pairLetters fun w hw v hv =>
      bound_of_rfc extendPairs_old extendPairs_new hc w hw v hv⟩
  · intro h
    obtain ⟨c, hc⟩ := matchBounded_extendPairs h
    exact ⟨c, fun w _ v hv => hc w v hv⟩

theorem matchBoundedOn_marked_extendPairs (R : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    MatchBoundedOn (Marked (pairSystem (extendPairs R))) (markedStarts (pairSystem (extendPairs R))) ↔
      MatchBounded (pairSystem R) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, matchBoundedBy_of_letters mem_pairLetters fun w hw v hv =>
      bound_of_marked extendPairs_old extendPairs_new hc w hw v hv⟩
  · intro h
    obtain ⟨c, hc⟩ := matchBounded_extendPairs h
    exact ⟨c, fun w _ v hv => matchBoundedBy_marked hc w v hv⟩

theorem primrec_extendPairs : Primrec extendPairs := by
  have t : Primrec fun p : List ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => p.2 := Primrec.snd
  have a := Primrec.fst.comp (Primrec.fst.comp t)
  have b := Primrec.snd.comp (Primrec.fst.comp t)
  have c := Primrec.fst.comp (Primrec.snd.comp t)
  have d := Primrec.snd.comp (Primrec.snd.comp t)
  have two : ∀ {γ : Type} [Primcodable γ] {f : γ → ℕ}, Primrec f → Primrec fun x => f x + 2 :=
    fun hf => Primrec.succ.comp (Primrec.succ.comp hf)
  have letters : Primrec pairLetters := by
    refine Primrec.list_flatMap Primrec.id ?_
    exact Primrec.list_cons.comp a (Primrec.list_cons.comp b
      (Primrec.list_cons.comp c (Primrec.list_cons.comp d (Primrec.const []))))
  refine Primrec.list_append.comp (Primrec.list_map Primrec.id ?_) (Primrec.list_map letters ?_)
  · exact ((two a).pair (two b)).pair ((two c).pair (two d))
  · exact (Primrec.const (0, 1)).pair ((two Primrec.snd).pair (Primrec.const 0))

theorem not_computable_matchBounded_rfc (berger : ¬ ComputablePred TilesPlane) :
    ¬ ComputablePred fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) =>
      MatchBoundedOn (pairSystem R) {w | RFC (pairSystem R) w} := fun h =>
  not_computable_matchBounded_two berger (ComputablePred.computable_of_manyOneReducible
    ⟨extendPairs, primrec_extendPairs.to_comp, fun R => (matchBoundedOn_rfc_extendPairs R).symm⟩ h)

theorem not_computable_matchBounded_marked (berger : ¬ ComputablePred TilesPlane) :
    ¬ ComputablePred fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) =>
      MatchBoundedOn (Marked (pairSystem R)) (markedStarts (pairSystem R)) := fun h =>
  not_computable_matchBounded_two berger (ComputablePred.computable_of_manyOneReducible
    ⟨extendPairs, primrec_extendPairs.to_comp, fun R => (matchBoundedOn_marked_extendPairs R).symm⟩ h)

end ObservationBoundary.Meta.MatchBounds
