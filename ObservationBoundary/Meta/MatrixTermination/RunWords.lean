/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.RunEquations

set_option autoImplicit false

/-!
# A fixed list of word equations for the runs of a queue machine

The equations of `RunEquations.lean` contain the start word. Here the equations depend on the machine only. The
start word stands in the two words `probe v 5` and `probe v 6`. A letter `loadT a` adds the letter `a` to the
start word, and two more letters go from the place of the start word to the first cell of the run. The words
differ in the last letter only. If the machine reaches its second final state, then the two words have the same
value in every monoid in which the equations hold. So the two words are a merged pair for every observer that
respects the equations.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

/-! ## The names and the equations -/

/-- The name of the test of a state. -/
def stateT (i : ℕ) : ℕ := 3 * i + 7

/-- The name of the test of a letter. -/
def letterT (i : ℕ) : ℕ := 3 * i + 8

/-- The name of the letter that adds a letter to the start word. -/
def loadT (i : ℕ) : ℕ := 3 * i + 9

/-- The word that reads the start word and then the letter `b`. The letter `2` is the start, the letter `3` goes to
the first cell of the start word, and the letter `4` goes to the run. -/
def probe (v : List ℕ) (b : ℕ) : List ℕ := 2 :: (v.map loadT ++ [3, 4, b])

section System

variable {Q A : Type} (M : QueueMachine Q A) (nq : Q → ℕ) (nm : A → ℕ)

/-- The equations of the start word. The letter `0` goes to the next cell, and the letter `1` goes to the place of
the writing. -/
def loadEqs (Al : List A) (i₀ : ℕ) : List (List ℕ × List ℕ) :=
  [([2, 1], [2, 3]), ([0, 4], [4, 0]), ([3, 4, 1], [1, 4]), ([3, 4, stateT i₀], [3, 4])] ++
    Al.flatMap fun a =>
      [([loadT (nm a), 3], [3, loadT (nm a)]), ([loadT (nm a), 1], [1, 0, loadT (nm a)]),
        ([1, loadT (nm a), letterT (nm a)], [1, loadT (nm a)]), ([0, loadT (nm a)], [loadT (nm a), 0]),
        ([letterT (nm a), 4, letterT (nm a)], [letterT (nm a), 4])] ++
          Al.map fun b => ([letterT (nm b), loadT (nm a), letterT (nm b)], [letterT (nm b), loadT (nm a)])

/-- The equations of one step in the state `q` with the first letter `a`. The letters `5` and `6` end the two
words. -/
def stepEqs (q : Q) (a : A) : List (List ℕ × List ℕ) :=
  [([stateT (nq q), letterT (nm a), 0, stateT (nq (M.next q a))], [stateT (nq q), letterT (nm a), 0]),
    ([stateT (nq q), letterT (nm a), 0, 1],
      [stateT (nq q), letterT (nm a), 1] ++ List.replicate (M.out q a).length 0),
    ([stateT (nq q), letterT (nm a), 0, 5], [stateT (nq q), letterT (nm a), 5]),
    ([stateT (nq q), letterT (nm a), 0, 6], [stateT (nq q), letterT (nm a), 6])] ++
      (List.range (M.out q a).length).map fun r =>
        ([stateT (nq q), letterT (nm a), 1] ++ (List.replicate r 0 ++ [letterT (((M.out q a).map nm).getD r 0)]),
          [stateT (nq q), letterT (nm a), 1] ++ List.replicate r 0)

open scoped Classical in
/-- The equations of the machine with the final states `z₀` and `z₁` and the start state `q₀`. The two letters `5`
and `6` agree in the state `z₁`. -/
noncomputable def sysEqs (z₀ z₁ q₀ : Q) (Ql : List Q) (Al : List A) : List (List ℕ × List ℕ) :=
  loadEqs nm Al (nq q₀) ++ ([stateT (nq z₁), 5], [stateT (nq z₁), 6]) ::
    Ql.flatMap fun q => if q = z₀ then [] else Al.flatMap fun a => stepEqs M nq nm q a

variable {M nq nm} {z₀ z₁ q₀ : Q} {Ql : List Q} {Al : List A}

theorem mem_sys_load {e : List ℕ × List ℕ} (h : e ∈ loadEqs nm Al (nq q₀)) :
    e ∈ sysEqs M nq nm z₀ z₁ q₀ Ql Al := List.mem_append_left _ h

theorem mem_sys_final : ([stateT (nq z₁), 5], [stateT (nq z₁), 6]) ∈ sysEqs M nq nm z₀ z₁ q₀ Ql Al :=
  List.mem_append_right _ List.mem_cons_self

theorem mem_sys_step {q : Q} {a : A} (hq : q ∈ Ql) (ha : a ∈ Al) (hz : q ≠ z₀) {e : List ℕ × List ℕ}
    (h : e ∈ stepEqs M nq nm q a) : e ∈ sysEqs M nq nm z₀ z₁ q₀ Ql Al :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨q, hq, by
    rw [if_neg hz]
    exact List.mem_flatMap.2 ⟨a, ha, h⟩⟩))

theorem mem_load_letter {a : A} (ha : a ∈ Al) {i₀ : ℕ} {e : List ℕ × List ℕ}
    (h : e ∈ [([loadT (nm a), 3], [3, loadT (nm a)]), ([loadT (nm a), 1], [1, 0, loadT (nm a)]),
        ([1, loadT (nm a), letterT (nm a)], [1, loadT (nm a)]), ([0, loadT (nm a)], [loadT (nm a), 0]),
        ([letterT (nm a), 4, letterT (nm a)], [letterT (nm a), 4])] ++
          Al.map fun b => ([letterT (nm b), loadT (nm a), letterT (nm b)], [letterT (nm b), loadT (nm a)])) :
    e ∈ loadEqs nm Al i₀ := List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, h⟩)

/-- The cases of an equation of the system. -/
theorem sys_cases {e : List ℕ × List ℕ} (h : e ∈ sysEqs M nq nm z₀ z₁ q₀ Ql Al) :
    e ∈ loadEqs nm Al (nq q₀) ∨ e = ([stateT (nq z₁), 5], [stateT (nq z₁), 6]) ∨
      ∃ q a, q ≠ z₀ ∧ e ∈ stepEqs M nq nm q a := by
  rcases List.mem_append.1 h with h | h
  · exact Or.inl h
  · rcases List.mem_cons.1 h with h | h
    · exact Or.inr (Or.inl h)
    · obtain ⟨q, _, h⟩ := List.mem_flatMap.1 h
      split_ifs at h with hq
      · cases h
      · obtain ⟨a, _, h⟩ := List.mem_flatMap.1 h
        exact Or.inr (Or.inr ⟨q, a, hq, h⟩)

end System

/-! ## The value of a word in a monoid -/

section Value

variable {𝓜 : Type*} [Monoid 𝓜]

/-- The value of a word. -/
def valW (g : ℕ → 𝓜) (w : List ℕ) : 𝓜 := (w.map g).prod

theorem valW_nil (g : ℕ → 𝓜) : valW g [] = 1 := rfl

theorem valW_cons (g : ℕ → 𝓜) (a : ℕ) (w : List ℕ) : valW g (a :: w) = g a * valW g w := by
  rw [valW, List.map_cons, List.prod_cons]
  rfl

theorem valW_append (g : ℕ → 𝓜) (u v : List ℕ) : valW g (u ++ v) = valW g u * valW g v := by
  rw [valW, List.map_append, List.prod_append]
  rfl

theorem valW_zeros (g : ℕ → 𝓜) (n : ℕ) : valW g (List.replicate n 0) = g 0 ^ n := by
  rw [valW, List.map_replicate, List.prod_replicate]

end Value

/-! ## The two words agree after the second final state -/

section Merge

variable {Q A : Type} {M : QueueMachine Q A} {nq : Q → ℕ} {nm : A → ℕ} {z₀ z₁ q₀ : Q} {Ql : List Q}
  {Al : List A} {𝓜 : Type*} [Monoid 𝓜]

/-- Let the equations hold in a monoid. If the machine reaches the final state `z₁` from the start word
`w`, then the two words `probe w 5` and `probe w 6` have the same value. -/
theorem merge_of_run (g : ℕ → 𝓜) (h : ∀ e ∈ sysEqs M nq nm z₀ z₁ q₀ Ql Al, valW g e.1 = valW g e.2)
    (hQ : ∀ q, q ∈ Ql) (hA : ∀ b, b ∈ Al) (hz : z₀ ≠ z₁) (hz₀ : ∀ a, M.next z₀ a = z₀)
    (hz₁ : ∀ a, M.next z₁ a = z₁) {w : List A} (hne : ∀ i, (M.run (q₀, w) i).2 ≠ [])
    (hr : M.Reaches (q₀, w) z₁) : valW g (probe (w.map nm) 5) = valW g (probe (w.map nm) 6) := by
  -- the equations of the start word
  have l1 : g 2 * g 1 = g 2 * g 3 := by
    have := h _ (mem_sys_load (e := ([2, 1], [2, 3])) (by simp [loadEqs]))
    simpa [valW] using this
  have l2 : g 0 * g 4 = g 4 * g 0 := by
    have := h _ (mem_sys_load (e := ([0, 4], [4, 0])) (by simp [loadEqs]))
    simpa [valW] using this
  have l3 : g 3 * g 4 * g 1 = g 1 * g 4 := by
    have := h _ (mem_sys_load (e := ([3, 4, 1], [1, 4])) (by simp [loadEqs]))
    simpa [valW, ← mul_assoc] using this
  have l4 : g 3 * g 4 * g (stateT (nq q₀)) = g 3 * g 4 := by
    have := h _ (mem_sys_load (e := ([3, 4, stateT (nq q₀)], [3, 4])) (by simp [loadEqs]))
    simpa [valW, ← mul_assoc] using this
  have a1 : ∀ a, g (loadT (nm a)) * g 3 = g 3 * g (loadT (nm a)) := fun a => by
    have := h _ (mem_sys_load (mem_load_letter (hA a) (e := ([loadT (nm a), 3], [3, loadT (nm a)])) (by simp)))
    simpa [valW] using this
  have a2 : ∀ a, g (loadT (nm a)) * g 1 = g 1 * g 0 * g (loadT (nm a)) := fun a => by
    have := h _ (mem_sys_load (mem_load_letter (hA a) (e := ([loadT (nm a), 1], [1, 0, loadT (nm a)])) (by simp)))
    simpa [valW, ← mul_assoc] using this
  have a3 : ∀ a, g 1 * g (loadT (nm a)) * g (letterT (nm a)) = g 1 * g (loadT (nm a)) := fun a => by
    have := h _ (mem_sys_load (mem_load_letter (hA a) (e := ([1, loadT (nm a), letterT (nm a)], [1, loadT (nm a)]))
      (by simp)))
    simpa [valW, ← mul_assoc] using this
  have a4 : ∀ a, g 0 * g (loadT (nm a)) = g (loadT (nm a)) * g 0 := fun a => by
    have := h _ (mem_sys_load (mem_load_letter (hA a) (e := ([0, loadT (nm a)], [loadT (nm a), 0])) (by simp)))
    simpa [valW] using this
  have a5 : ∀ a, g (letterT (nm a)) * g 4 * g (letterT (nm a)) = g (letterT (nm a)) * g 4 := fun a => by
    have := h _ (mem_sys_load (mem_load_letter (hA a) (e := ([letterT (nm a), 4, letterT (nm a)], [letterT (nm a), 4]))
      (by simp)))
    simpa [valW, ← mul_assoc] using this
  have a6 : ∀ a b, g (letterT (nm b)) * g (loadT (nm a)) * g (letterT (nm b)) = g (letterT (nm b)) * g (loadT (nm a)) :=
    fun a b => by
      have := h _ (mem_sys_load (mem_load_letter (hA a)
        (e := ([letterT (nm b), loadT (nm a), letterT (nm b)], [letterT (nm b), loadT (nm a)]))
        (List.mem_append_right _ (List.mem_map.2 ⟨b, hA b, rfl⟩))))
      simpa [valW, ← mul_assoc] using this
  have x4 : ∀ n, g 0 ^ n * g 4 = g 4 * g 0 ^ n := fun n =>
    (((show Commute (g 0) (g 4) from l2).pow_left n))
  have xI : ∀ a n, g 0 ^ n * g (loadT (nm a)) = g (loadT (nm a)) * g 0 ^ n := fun a n =>
    (((show Commute (g 0) (g (loadT (nm a))) from a4 a).pow_left n))
  -- the start word
  obtain ⟨W, hW0⟩ : ∃ W : List A → 𝓜, ∀ u, W u = g 2 * valW g (u.map fun a => loadT (nm a)) :=
    ⟨_, fun _ => rfl⟩
  have hW : ∀ u a, W (u ++ [a]) = W u * g (loadT (nm a)) := fun u a => by
    rw [hW0, hW0, List.map_append, valW_append, List.map_singleton, valW_cons, valW_nil, mul_one, ← mul_assoc]
  have start : ∀ u : List A, W u * g 1 = W u * g 3 * g 0 ^ u.length ∧
      ∀ r b, u[r]? = some b → W u * g 3 * g 0 ^ r * g (letterT (nm b)) = W u * g 3 * g 0 ^ r := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      refine ⟨?_, fun r b hb => by simp at hb⟩
      rw [hW0, List.map_nil, valW_nil, mul_one, l1, List.length_nil, pow_zero, mul_one]
    | append_singleton u a ih =>
      obtain ⟨e1, e2⟩ := ih
      have e3 : ∀ r, W (u ++ [a]) * g 3 * g 0 ^ r = W u * g 3 * g 0 ^ r * g (loadT (nm a)) := fun r => by
        rw [hW, mul_assoc (W u), a1, ← mul_assoc, mul_assoc, ← xI, ← mul_assoc]
      refine ⟨?_, fun r b hb => ?_⟩
      · rw [List.length_append, List.length_singleton, e3, hW, mul_assoc, a2, ← mul_assoc, ← mul_assoc, e1,
          pow_succ, ← mul_assoc]
      · rw [e3]
        by_cases hr : r < u.length
        · rw [List.getElem?_append_left hr] at hb
          have e4 := e2 r b hb
          rw [← e4]
          rw [mul_assoc (W u * g 3 * g 0 ^ r), mul_assoc (W u * g 3 * g 0 ^ r), a6]
        · rw [List.getElem?_append_right (by omega)] at hb
          have hr' : r = u.length := by
            have h1 := (List.getElem?_eq_some_iff.1 hb).1
            rw [List.length_singleton] at h1
            omega
          subst hr'
          rw [Nat.sub_self] at hb
          have hb' : a = b := Option.some.inj hb
          subst hb'
          have e5 := congrArg (fun y => W u * y) (a3 a)
          simp only [← mul_assoc] at e5
          rw [← e1]
          exact e5
  obtain ⟨s1, s2⟩ := start w
  -- the first cell of the run
  have d1 : W w * g 3 * g 4 * g (stateT (nq q₀)) = W w * g 3 * g 4 := by
    rw [mul_assoc (W w), mul_assoc (W w), l4]
  have d2 : W w * g 3 * g 4 * g 1 = W w * g 3 * g 4 * g 0 ^ w.length := by
    have e1 : W w * g 3 * g 4 * g 1 = W w * (g 3 * g 4 * g 1) := by simp only [mul_assoc]
    rw [e1, l3, ← mul_assoc, s1, mul_assoc (W w * g 3), x4, ← mul_assoc]
  have d3 : ∀ r b, w[r]? = some b →
      W w * g 3 * g 4 * g 0 ^ r * g (letterT (nm b)) = W w * g 3 * g 4 * g 0 ^ r := by
    intro r b hb
    have e1 : W w * g 3 * g 4 * g 0 ^ r = W w * g 3 * g 0 ^ r * g (letterT (nm b)) * g 4 := by
      rw [s2 r b hb, mul_assoc (W w * g 3), ← x4, ← mul_assoc]
    rw [e1]
    rw [mul_assoc (W w * g 3 * g 0 ^ r), mul_assoc (W w * g 3 * g 0 ^ r), a5]
  -- the equations of the machine
  have step : ∀ q a, q ≠ z₀ → ∀ e ∈ stepEqs M nq nm q a, valW g e.1 = valW g e.2 := fun q a hq e he =>
    h e (mem_sys_step (hQ q) (hA a) hq he)
  have r1 : ∀ q a, q ≠ z₀ → g (stateT (nq q)) * g (letterT (nm a)) * g 0 * g (stateT (nq (M.next q a))) =
      g (stateT (nq q)) * g (letterT (nm a)) * g 0 := fun q a hq => by
    have := step q a hq _ (List.mem_append_left _ List.mem_cons_self)
    simpa [valW, ← mul_assoc] using this
  have r2 : ∀ q a, q ≠ z₀ → g (stateT (nq q)) * g (letterT (nm a)) * g 0 * g 1 =
      g (stateT (nq q)) * g (letterT (nm a)) * g 1 * g 0 ^ (M.out q a).length := fun q a hq => by
    have := step q a hq _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [valW_append, valW_zeros] at this
    simpa [valW, ← mul_assoc] using this
  have r3 : ∀ q a, q ≠ z₀ → ∀ r b, (M.out q a)[r]? = some b →
      g (stateT (nq q)) * g (letterT (nm a)) * g 1 * g 0 ^ r * g (letterT (nm b)) =
        g (stateT (nq q)) * g (letterT (nm a)) * g 1 * g 0 ^ r := by
    intro q a hq r b hb
    have h1 : r < (M.out q a).length := (List.getElem?_eq_some_iff.1 hb).1
    have h2 : ((M.out q a).map nm).getD r 0 = nm b := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hb]
      rfl
    have := step q a hq _ (List.mem_append_right _ (List.mem_map.2 ⟨r, List.mem_range.2 h1, rfl⟩))
    rw [h2, valW_append, valW_append, valW_append, valW_zeros] at this
    simpa [valW, ← mul_assoc] using this
  have r4 : ∀ q a, q ≠ z₀ → ∀ b, b = 5 ∨ b = 6 → g (stateT (nq q)) * g (letterT (nm a)) * g 0 * g b =
      g (stateT (nq q)) * g (letterT (nm a)) * g b := by
    intro q a hq b hb
    have h1 : (([stateT (nq q), letterT (nm a), 0, b], [stateT (nq q), letterT (nm a), b]) : List ℕ × List ℕ) ∈
        stepEqs M nq nm q a := by
      refine List.mem_append_left _ ?_
      rcases hb with rfl | rfl <;> simp
    have := step q a hq _ h1
    simpa [valW, ← mul_assoc] using this
  have hno : ∀ i, (M.run (q₀, w) i).1 ≠ z₀ := fun i hi =>
    QueueMachine.not_both hz hz₀ hz₁ ⟨i, hi⟩ hr
  have run := fun i => run_in_monoid M z₀ (t := fun q => g (stateT (nq q))) (s := fun a => g (letterT (nm a)))
    (x := g 0) (u := g 1) (d := W w * g 3 * g 4) r1 r2 r3 d1 d2 d3 hne i fun j _ => hno j
  -- the last letter goes back along the run
  have back : ∀ b, b = 5 ∨ b = 6 → ∀ i, W w * g 3 * g 4 * g b = W w * g 3 * g 4 * g 0 ^ i * g b := by
    intro b hb i
    induction i with
    | zero => rw [pow_zero, mul_one]
    | succ i ih =>
      obtain ⟨e1, _, e3⟩ := run i
      obtain ⟨a, v, hv⟩ : ∃ a v, (M.run (q₀, w) i).2 = a :: v := List.exists_cons_of_ne_nil (hne i)
      have e4 : W w * g 3 * g 4 * g 0 ^ i * g (letterT (nm a)) = W w * g 3 * g 4 * g 0 ^ i :=
        e3 0 a (by rw [hv]; rfl)
      have e1' : W w * g 3 * g 4 * g 0 ^ i * g (stateT (nq (M.run (q₀, w) i).1)) =
        W w * g 3 * g 4 * g 0 ^ i := e1
      have e5 : ∀ y : 𝓜, W w * g 3 * g 4 * g 0 ^ i * y = W w * g 3 * g 4 * g 0 ^ i *
          (g (stateT (nq (M.run (q₀, w) i).1)) * g (letterT (nm a)) * y) := fun y => by
        rw [← mul_assoc, ← mul_assoc, e1', e4]
      rw [ih, pow_succ, ← mul_assoc, mul_assoc _ (g 0) (g b), e5 (g b), e5 (g 0 * g b),
        ← mul_assoc _ (g 0) (g b), r4 _ a (hno i) b hb]
  obtain ⟨i, hi⟩ := hr
  have fin : g (stateT (nq z₁)) * g 5 = g (stateT (nq z₁)) * g 6 := by
    have := h _ mem_sys_final
    simpa [valW] using this
  have e6 : W w * g 3 * g 4 * g 0 ^ i * g (stateT (nq z₁)) = W w * g 3 * g 4 * g 0 ^ i := by
    have := (run i).1
    rwa [hi] at this
  have e7 : ∀ b, valW g (probe (w.map nm) b) = W w * g 3 * g 4 * g b := fun b => by
    rw [probe, valW_cons, valW_append, List.map_map, valW_cons, valW_cons, valW_cons, valW_nil, mul_one]
    rw [hW0]
    simp only [mul_assoc]
    rfl
  rw [e7, e7, back 5 (Or.inl rfl) i, back 6 (Or.inr rfl) i, ← e6, mul_assoc _ _ (g 5), mul_assoc _ _ (g 6), fin]

end Merge

/-! ## The two words are primitive recursive -/

theorem probe_primrec (b : ℕ) : Primrec fun v : List ℕ => probe v b := by
  have h1 : Primrec loadT := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
    (Primrec.const 9)
  exact Primrec.list_cons.comp (Primrec.const 2) (Primrec.list_append.comp
    (Primrec.list_map Primrec.id (h1.comp Primrec.snd).to₂) (Primrec.const [3, 4, b]))

theorem probe_length (v : List ℕ) (b c : ℕ) : (probe v b).length = (probe v c).length := by
  simp [probe]

theorem probe_ne_nil (v : List ℕ) (b : ℕ) : probe v b ≠ [] := List.cons_ne_nil _ _

/-- Both sides of each equation are nonempty. -/
theorem sys_nonempty {Q A : Type} {M : QueueMachine Q A} {nq : Q → ℕ} {nm : A → ℕ} {z₀ z₁ q₀ : Q}
    {Ql : List Q} {Al : List A} {e : List ℕ × List ℕ} (h : e ∈ sysEqs M nq nm z₀ z₁ q₀ Ql Al) :
    e.1 ≠ [] ∧ e.2 ≠ [] := by
  rcases sys_cases h with h | rfl | ⟨q, a, _, h⟩
  · rcases List.mem_append.1 h with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
    · obtain ⟨a, _, h⟩ := List.mem_flatMap.1 h
      rcases List.mem_append.1 h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
      · obtain ⟨b, _, rfl⟩ := List.mem_map.1 h
        exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
  · exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
  · rcases List.mem_append.1 h with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
    · obtain ⟨r, _, rfl⟩ := List.mem_map.1 h
      exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩

end ObservationBoundary.Meta.MatrixTermination
