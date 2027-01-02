/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.PositiveSolvability
import ObservationBoundary.Meta.MatrixTermination.Problem28

set_option autoImplicit false

/-!
# One fixed alphabet and two terminating rules for each enumerable set

The first equation of the rule compiler carries the termination marker.
Two further equations pin a base to two and a designated input to a power of that base.
Only a word length varies.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Problem28

def pinned (p : Input) (n : ℕ) : Eqs :=
  ((nv 1, []) :: (chainE p).1, ([nv 0], List.replicate n (nv 1)) :: (chainE p).2)

def family (p : Input) (n : ℕ) : Rules := tieSys (pinned p n)

def alphabet (p : Input) : List ℕ := [0,1,4] ++ (toE (pinned p 1)).flatMap (pathP [])

def Over (A : List ℕ) (rs : Rules) : Prop :=
  ∀ r ∈ rs, ∀ a ∈ r.1 ++ r.2, a ∈ A

theorem family_primrec (p : Input) : Primrec (family p) :=
  tieSys_primrec.comp (Primrec.pair (Primrec.const ((nv 1, []) :: (chainE p).1))
    (Primrec.list_cons.comp (Primrec.pair (Primrec.const [nv 0]) (replicate_primrec (nv 1)))
      (Primrec.const (chainE p).2)))

theorem pinned_iff {S : ℕ → Prop} {p : Input} (hp : Represents S p) (n : ℕ) :
    S n ↔ ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ (pinned p n) := by
  rw [hp n]
  constructor
  · rintro ⟨m, hm, h0, h1, h⟩
    refine ⟨allV m, allV_pos hm, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · simpa only [allV_nv, List.map_nil, List.prod_nil] using h1
      rcases List.mem_append.mp hr with hr | hr
      · exact plusL_allV m _ r hr
      · exact plusL_allV m _ r hr
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · simp only [List.map_replicate, List.prod_replicate, List.map_cons, List.map_nil,
          List.prod_singleton, allV_nv, h0, h1]
      rcases List.mem_cons.mp hr with rfl | hr
      · change allV m (nS 0 p.1) * 1 = allV m (nS 0 p.2) * 1
        rw [allV_nS, allV_nS, auxV_zero, auxV_zero, h]
      rcases List.mem_append.mp hr with hr | hr
      · exact monoL_allV m _ r hr
      · exact monoL_allV m _ r hr
  · rintro ⟨μ,hμ,hplus,hmul⟩
    have h1 : μ (nv 1) = 2 := hplus _ List.mem_cons_self
    have h0 := hmul _ List.mem_cons_self
    change ([nv 0].map μ).prod = ((List.replicate n (nv 1)).map μ).prod at h0
    simp only [List.map_replicate, List.prod_replicate, List.map_cons, List.map_nil,
      List.prod_singleton, h1] at h0
    refine ⟨fun k => μ (nv k), fun k => hμ _, h0, h1, ?_⟩
    have h2 : Solves μ (chainE p) := ⟨fun r hr => hplus r (List.mem_cons_of_mem _ hr),
      fun r hr => hmul r (List.mem_cons_of_mem _ hr)⟩
    have eu := value_of_solves hμ p.1 (fun r hr => h2.1 r (List.mem_append_left _ hr))
      fun r hr => h2.2 r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
    have ev := value_of_solves hμ p.2 (fun r hr => h2.1 r (List.mem_append_right _ hr))
      fun r hr => h2.2 r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))
    have e : μ (nS 0 p.1) * 1 = μ (nS 0 p.2) * 1 := h2.2 _ List.mem_cons_self
    omega

theorem family_over (p : Input) (n : ℕ) : Over (alphabet p) (family p n) := by
  intro r hr x hx
  have hm : x ∈ (tie1 (twice (pinned p n))).1 ++ ((tie1 (twice (pinned p n))).2 ++
      ((tie2 (twice (pinned p n))).1 ++ (tie2 (twice (pinned p n))).2)) := by
    rcases List.mem_cons.mp hr with rfl | hr
    · rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_append_left _ h)
    · rw [List.mem_singleton.mp hr] at hx
      exact List.mem_append_right _ (List.mem_append_right _ hx)
  rcases rule_letter hm with h | h | h
  · exact List.mem_append_left _ (by simp; omega)
  · exact List.mem_append_left _ (by simp [h])
  apply List.mem_append_right
  obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp h
  have he' : e ∈ toE (pinned p n) := (List.mem_append.mp he).elim id id
  let a := nv 0 + 5
  let b := nv 1 + 5
  let special (k : ℕ) : Eqn := (false, [a], List.replicate k b)
  have split : e ∈ toE (pinned p 1) ∨ e = special n := by
    simp only [toE, pinned, List.map_cons, List.mem_cons, List.mem_append, shift,
      List.map_nil, List.map_replicate, special, a, b] at he' ⊢
    tauto
  rcases split with he | rfl
  · exact List.mem_flatMap.mpr ⟨_, he, hxe⟩
  apply List.mem_flatMap.mpr
  refine ⟨special 1, ?_, ?_⟩
  · apply List.mem_cons_of_mem
    apply List.mem_append_right
    simp only [pinned, List.map_cons, shift, List.map_replicate, List.map_nil, special, a, b]
    exact List.mem_cons_self
  · have hn : x ∈ List.replicate n b → x = b := fun h => (List.mem_replicate.mp h).2
    simp only [special, pathP, List.mem_append, List.mem_singleton, List.not_mem_nil,
      List.replicate_succ, List.replicate_zero] at hxe ⊢
    tauto

theorem every_enumerable {S : ℕ → Prop} (h : REPred S) :
    ∃ (A : List ℕ) (u : ℕ → Rules), Primrec u ∧
      (∀ n, ProperPair (u n) ∧ Over A (u n) ∧ StrTerminates (u n)) ∧
      ∀ X : Rules → Prop, Between u X → ∀ n, (S n ↔ X (u n)) := by
  obtain ⟨p,hp⟩ := enumerable_equation h
  refine ⟨alphabet p, family p, family_primrec p,
    fun n => ⟨proper _, family_over _ _, tie_terminates _⟩, ?_⟩
  intro X hX n
  exact (pinned_iff hp n).trans (recovered (t := pinned p) hX n)

/-- A single family, over a fixed alphabet, works for all predicates in the interval.
There is no halting requirement on any string system outside that family. -/
theorem fixed_alphabet :
    ∃ (A : List ℕ) (u : ℕ → Rules), Primrec u ∧
      (∀ n, ProperPair (u n) ∧ Over A (u n) ∧ StrTerminates (u n)) ∧
      ∀ X : Rules → Prop, Between u X →
        ¬ ∃ f : Rules →. Bool, Partrec f ∧
            ∀ n, ∃ b, b ∈ f (u n) ∧ (b = true ↔ X (u n)) := by
  obtain ⟨A,u,hu,hp,he⟩ := every_enumerable halts_enumerable
  refine ⟨A,u,hu,hp,?_⟩
  rintro X hX ⟨f,hf,h⟩
  apply no_partial halts_undecidable hu.to_comp hf
  intro n
  obtain ⟨b,hb,hbX⟩ := h n
  exact ⟨b,hb,hbX.trans (he X hX n).symm⟩

/-- The existence decision in the summary of RTA Problem 28. -/
theorem rta28 :
    ∃ A : List ℕ, ¬ ∃ f : Rules →. Bool, Partrec f ∧
      ∀ rs, ProperPair rs → Over A rs → StrTerminates rs →
        ∃ b, b ∈ f rs ∧ (b = true ↔ ExpOriented rs) := by
  obtain ⟨A,u,_,hp,he⟩ := fixed_alphabet
  have hn : ∀ n, u n ≠ [] := by
    intro n
    obtain ⟨_,_,_,_,h,_⟩ := (hp n).1
    rw [h]
    exact List.cons_ne_nil _ _
  refine ⟨A, ?_⟩
  rintro ⟨f,hf,h⟩
  exact he ExpOriented (exponential_between hn)
    ⟨f,hf,fun n => h _ (hp n).1 (hp n).2.1 (hp n).2.2⟩

theorem term_choice :
    ¬ ∃ f : Rule →. Bool, Partrec f ∧ ∀ x, TermTerminates x →
      ∃ b, b ∈ f x ∧ (b = true ↔ ∃ c, ExpTermOrientable c x) :=
  term_some_tail positive_undecidable

theorem supplied_test :
    ¬ ∃ f : Rule →. Bool, Partrec f ∧
      ∀ l r : Term (sig ℕ) ℕ, Four l → Four r → (∀ x, l ≠ .var x) → l ≠ r →
      (∀ x, Occurs x r → Occurs x l) → safeI.Orients l r →
      ∃ b, b ∈ f (code l, code r) ∧ (b = true ↔ fixI.Orients l r) :=
  no_fixed_check positive_undecidable

end ObservationBoundary.Meta.MatrixTermination.Problem28
