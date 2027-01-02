/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelSize

set_option autoImplicit false

/-! # Arithmetic circuits and short quartic equations

A gate has one fresh output. The comparison of the two circuit outputs has
its own equation. Degrees and counts refer to the two lists before cancellation.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

abbrev Equation := List (List ℕ) × List (List ℕ)

/-- A syntactic degree bound, independent of cancellation or the coefficient domain. -/
def DegreeAtMost (k : ℕ) (e : Equation) : Prop :=
  ∀ w ∈ e.1 ++ e.2, w.length ≤ k

def LocalEquation (e : Equation) : Prop := DegreeAtMost 2 e ∧ occurrences e ≤ 3

theorem mul_degree {p q : List (List ℕ)}
    (hp : ∀ w ∈ p, w.length ≤ 2) (hq : ∀ w ∈ q, w.length ≤ 2) :
    ∀ w ∈ mulP p q, w.length ≤ 4 := by
  intro w hw
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hw
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  rw [List.length_append]
  exact Nat.add_le_add (hp a ha) (hq b hb)

theorem allE_degree {l : List Equation} (h : ∀ e ∈ l, DegreeAtMost 2 e) :
    DegreeAtMost 4 (allE l) := by
  intro w hw
  have sides (e : Equation) (he : e ∈ l) :
      (∀ v ∈ e.1, v.length ≤ 2) ∧ (∀ v ∈ e.2, v.length ≤ 2) :=
    ⟨fun v hv => h e he v (List.mem_append_left _ hv),
     fun v hv => h e he v (List.mem_append_right _ hv)⟩
  rcases List.mem_append.mp hw with hl | hr
  · obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hl
    obtain ⟨a,b⟩ := sides e he
    exact (List.mem_append.mp hmem).elim (mul_degree a a w) (mul_degree b b w)
  · obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hr
    obtain ⟨a,b⟩ := sides e he
    exact (List.mem_append.mp hmem).elim (mul_degree a b w) (mul_degree a b w)

theorem allE_linear {l : List Equation} (h : ∀ e ∈ l, occurrences e ≤ 3) :
    occurrences (allE l) ≤ 9 * l.length := by
  rw [allE_count]
  induction l with
  | nil => simp
  | cons a l ih =>
    have hb : occurrences a ^ 2 ≤ 9 := Nat.pow_le_pow_left (h a List.mem_cons_self) 2
    have ht := ih fun e he => h e (List.mem_cons_of_mem _ he)
    rw [List.map_cons, List.sum_cons, List.length_cons]
    omega

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

/-- Each local equation contributes at most nine monomials, counted with repetitions. -/
theorem quartic_assembly (m : ℕ → R) {l : List Equation} (h : ∀ e ∈ l, LocalEquation e) :
    (Holds m (allE l) ↔ ∀ e ∈ l, Holds m e) ∧ DegreeAtMost 4 (allE l) ∧
      occurrences (allE l) ≤ 9 * l.length :=
  ⟨holds_allE m l, allE_degree (fun e he => (h e he).1), allE_linear (fun e he => (h e he).2)⟩

namespace Circuit

/-- A register contains an input or the value of an earlier gate. -/
inductive Gate
  | zero
  | one
  | add (i j : ℕ)
  | mul (i j : ℕ)

def Gate.readsBelow (b : ℕ) : Gate → Prop
  | .zero | .one => True
  | .add i j | .mul i j => i < b ∧ j < b

def Gate.eval {S : Type*} [CommSemiring S] (m : ℕ → S) : Gate → S
  | .zero => 0
  | .one => 1
  | .add i j => m i + m j
  | .mul i j => m i * m j

def Gate.eqn (b : ℕ) : Gate → Equation
  | .zero => ([[b]], [])
  | .one => ([[b]], [[]])
  | .add i j => ([[b]], [[i],[j]])
  | .mul i j => ([[b]], [[i,j]])

theorem Gate.small (b : ℕ) (g : Gate) : LocalEquation (g.eqn b) := by
  cases g <;> simp [LocalEquation, DegreeAtMost, occurrences, eqn]

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem Gate.holds (m : ℕ → R) (b : ℕ) (g : Gate) :
    Holds m (g.eqn b) ↔ m b = g.eval m := by
  cases g <;> simp [Holds, value, eqn, eval]

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem Gate.agree {b : ℕ} {g : Gate} (hg : g.readsBelow b) {m m' : ℕ → R}
    (h : ∀ k < b, m k = m' k) : g.eval m = g.eval m' := by
  cases g with
  | zero | one => rfl
  | add i j | mul i j =>
    obtain ⟨hi,hj⟩ := hg
    simp only [eval,h i hi,h j hj]

/-- At the next gate b is the first free register. -/
def Ordered : ℕ → List Gate → Prop
  | _, [] => True
  | b, g :: l => g.readsBelow b ∧ Ordered (b+1) l

def run {S : Type*} [CommSemiring S] : ℕ → List Gate → (ℕ → S) → (ℕ → S)
  | _, [], m => m
  | b, g :: l, m => run (b+1) l (Function.update m b (g.eval m))

def eqns : ℕ → List Gate → List Equation
  | _, [] => []
  | b, g :: l => g.eqn b :: eqns (b+1) l

theorem eqns_length (b : ℕ) (l : List Gate) : (eqns b l).length = l.length := by
  induction l generalizing b with
  | nil => rfl
  | cons g l ih => rw [eqns, List.length_cons, List.length_cons, ih]

theorem eqns_small (b : ℕ) (l : List Gate) : ∀ e ∈ eqns b l, LocalEquation e := by
  induction l generalizing b with
  | nil => simp [eqns]
  | cons g l ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | hl
    · exact Gate.small b g
    exact ih _ _ hl

section Evaluation
variable {S : Type*} [CommSemiring S]

theorem run_before (m : ℕ → S) (b : ℕ) (l : List Gate) :
    ∀ k < b, run b l m k = m k := by
  induction l generalizing b m with
  | nil => intro k _; rfl
  | cons g l ih =>
    intro k hk
    rw [run, ih _ _ k (by omega), Function.update_of_ne (ne_of_lt hk)]

theorem run_solves {b : ℕ} {l : List Gate} (hl : Ordered b l) (m : ℕ → S) :
    ∀ e ∈ eqns b l, Holds (run b l m) e := by
  induction l generalizing b m with
  | nil => simp [eqns]
  | cons g l ih =>
    obtain ⟨hg, ht⟩ := hl
    intro e he
    rw [run]
    rcases List.mem_cons.mp he with rfl | h
    · rw [Gate.holds, run_before _ _ _ b (Nat.lt_succ_self b), Function.update_self]
      apply Gate.agree hg
      intro k hk
      rw [run_before _ _ _ k (by omega), Function.update_of_ne (ne_of_lt hk)]
    · exact ih ht _ _ h

theorem run_fixed {b : ℕ} {l : List Gate} (m : ℕ → S)
    (h : ∀ e ∈ eqns b l, Holds m e) : run b l m = m := by
  induction l generalizing b with
  | nil => rfl
  | cons g l ih =>
    have hg : m b = g.eval m := (Gate.holds _ _ _).mp (h _ List.mem_cons_self)
    rw [run, ← hg, Function.update_eq_self]
    exact ih (fun _ he => h _ (List.mem_cons_of_mem _ he))

end Evaluation

def output (x y : ℕ) : Equation := ([[x]], [[y]])

def compile (b : ℕ) (l : List Gate) (x y : ℕ) : Equation :=
  allE (output x y :: eqns b l)

/-- A solution of the equation is already a consistent assignment.
Evaluation of an ordered list extends an input to such an assignment. -/
theorem equivalent {b : ℕ} {l : List Gate} (hl : Ordered b l) (x y : ℕ) :
    Solvable R (compile b l x y) ↔ ∃ m : ℕ → R, run b l m x = run b l m y := by
  have hout (m : ℕ → R) : Holds m (output x y) ↔ m x = m y := by
    simp [Holds, output, value_unknown]
  constructor
  · rintro ⟨m,hm⟩
    have he := (holds_allE m (output x y :: eqns b l)).mp hm
    refine ⟨m, ?_⟩
    rw [run_fixed m (fun _ h => he _ (List.mem_cons_of_mem _ h))]
    exact (hout m).mp (he _ List.mem_cons_self)
  · rintro ⟨m,hm⟩
    refine ⟨run b l m, (holds_allE _ _).mpr ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact (hout _).mpr hm
    · exact run_solves hl m _ h

/-- Ordered gates depend only on the initial inputs and previously assigned registers. -/
theorem run_agrees {S : Type*} [CommSemiring S] {b : ℕ} {l : List Gate}
    (hl : Ordered b l) {m n : ℕ → S} (h : ∀ k < b, m k = n k) :
    ∀ k < b + l.length, run b l m k = run b l n k := by
  induction l generalizing b m n with
  | nil => simpa only [List.length_nil, add_zero, run] using h
  | cons g l ih =>
    obtain ⟨hg,ht⟩ := hl
    intro k hk
    rw [run,run]
    have he := Gate.agree hg h
    rw [List.length_cons] at hk
    refine ih ht ?_ k (by omega)
    intro j hj
    by_cases hb : j = b
    · subst j
      rw [Function.update_self, Function.update_self, he]
    rw [Function.update_of_ne hb, Function.update_of_ne hb]
    exact h j (by omega)

/-- The compiled equation has a solution extending given inputs exactly for equal output values. -/
theorem extends_iff {b : ℕ} {l : List Gate} (hl : Ordered b l)
    {x y : ℕ} (hx : x < b + l.length) (hy : y < b + l.length) (m : ℕ → R) :
    (∃ n : ℕ → R, (∀ k < b, m k = n k) ∧ Holds n (compile b l x y)) ↔
      run b l m x = run b l m y := by
  have hout (n : ℕ → R) : Holds n (output x y) ↔ n x = n y := by
    simp [Holds, output, value_unknown]
  constructor
  · rintro ⟨n,hn,he⟩
    have hh := (holds_allE n (output x y :: eqns b l)).mp he
    have fixed := run_fixed (b := b) (l := l) n (fun _ h => hh _ (List.mem_cons_of_mem _ h))
    rw [run_agrees hl hn x hx, run_agrees hl hn y hy, fixed]
    exact (hout n).mp (hh _ List.mem_cons_self)
  · intro he
    refine ⟨run b l m, fun k hk => (run_before m b l k hk).symm, (holds_allE _ _).mpr ?_⟩
    intro e hg
    rcases List.mem_cons.mp hg with rfl | h
    · exact (hout _).mpr he
    · exact run_solves hl m _ h

/-- The final comparison adds four occurrences. -/
theorem size_bound (b : ℕ) (l : List Gate) (x y : ℕ) :
    DegreeAtMost 4 (compile b l x y) ∧ occurrences (compile b l x y) ≤ 9 * l.length + 4 := by
  constructor
  · apply allE_degree
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · simp [DegreeAtMost, output]
    · exact (eqns_small b l _ h).1
  · have h := allE_linear (l := eqns b l) (fun _ he => (eqns_small b l _ he).2)
    rw [eqns_length, allE_count] at h
    rw [compile, allE_count, List.map_cons, List.sum_cons]
    have he : occurrences (output x y) = 2 := rfl
    rw [he]
    omega

theorem level_iff [Archimedean R] {b D s : ℕ} {l : List Gate} (hl : Ordered b l)
    (hs : 1 ≤ s) (x y : ℕ) :
    Steps R (D+2) s (sys D (compile b l x y)) [] ↔
      ∃ m : ℕ → R, run b l m x = run b l m y :=
  (steps_iff hs).trans (equivalent hl x y)

theorem rule_bound (D b : ℕ) (l : List Gate) (x y : ℕ) :
    (sys D (compile b l x y)).length ≤ 4*D + 504*l.length + 237 := by
  let p := compile b l x y
  have h := size_bound b l x y
  have aux : ∀ ps : List (List ℕ), (∀ w ∈ ps, w.length ≤ 4) →
      (ps.map List.length).sum ≤ 4*ps.length := by
    intro ps hp
    induction ps with
    | nil => simp
    | cons a ps ih =>
      have h₀ := hp a List.mem_cons_self
      have h₁ := ih fun _ hw => hp _ (List.mem_cons_of_mem _ hw)
      rw [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have hw := words_length_bound p
  have ha := aux (p.1 ++ p.2) h.1
  rw [List.length_append] at ha
  have hn : p.1.length + p.2.length ≤ 9*l.length + 4 := h.2
  change (sys D p).length ≤ _
  rw [sys_length_formula]
  omega

end Circuit

end ObservationBoundary.Meta.MatrixTermination.Levels
