/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.OneRulePolynomial

set_option autoImplicit false

/-!
# Finite string rewriting systems and polynomials over the natural numbers

For a finite string rewriting system `rs` the file adds two letters `p`, `q` and one rule `p q -> q x p` for
each letter `x` of `rs`. In an orientation by strictly monotone polynomials the additional rule forces degree
one for the letter `x`. So polynomials orient the enlarged system if and only if linear functions orient `rs`.
The enlarged system terminates if `rs` terminates, since the additional rules lower the number of pairs of a
letter `p` in front of a letter `q`. The undecidability for linear functions gives the undecidability for
polynomials.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Polynomial

section DegreeRules

/-- The letters of the rules. -/
def ruleLetters (rs : List (List ℕ × List ℕ)) : List ℕ := rs.flatMap fun ρ => ρ.1 ++ ρ.2

/-- A word with all letters moved by two places. -/
def up (w : List ℕ) : List ℕ := w.map fun a => a + 2

/-- The rule `p q -> q x p` with `p = 0`, `q = 1` and the moved letter `x`. -/
def degRule (x : ℕ) : List ℕ × List ℕ := ([0, 1], [1, x + 2, 0])

/-- The enlarged system. -/
def degSys (rs : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  rs.map (fun ρ => (up ρ.1, up ρ.2)) ++ (ruleLetters rs).map degRule

variable {rs : List (List ℕ × List ℕ)}

theorem mem_ruleLetters {ρ : List ℕ × List ℕ} (hρ : ρ ∈ rs) :
    (∀ a ∈ ρ.1, a ∈ ruleLetters rs) ∧ ∀ a ∈ ρ.2, a ∈ ruleLetters rs :=
  ⟨fun _ ha => List.mem_flatMap.2 ⟨ρ, hρ, List.mem_append_left _ ha⟩,
    fun _ ha => List.mem_flatMap.2 ⟨ρ, hρ, List.mem_append_right _ ha⟩⟩

theorem wval_up (f : ℕ → ℕ → ℕ) (w : List ℕ) (x : ℕ) :
    wval f (up w) x = wval (fun a => f (a + 2)) w x := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (f (a + 2)) ih

/-- Strictly monotone polynomials that orient the enlarged system give linear functions for `rs`. -/
theorem linear_of_degSys (h : PolyOriented (degSys rs)) : LinOriented rs := by
  classical
  obtain ⟨f, h1, h2⟩ := h
  have hf := fun a => (h1 a).1
  choose p hp using fun a => (h1 a).2
  have hd : ∀ a, 0 < (p a).natDegree := fun a => (poly_facts (hf a) (hp a)).1
  have hlin : ∀ a, ∃ c b, 1 ≤ c ∧ (a ∈ ruleLetters rs → ∀ y, f (a + 2) y = c * y + b) := fun a => by
    by_cases ha : a ∈ ruleLetters rs
    · have h3 : (p (a + 2)).natDegree = 1 := by
        by_contra h4
        have h5 := h2 (degRule a) (List.mem_append_right _ (List.mem_map_of_mem ha))
        have h6 : (wpoly p [0, 1]).natDegree < (wpoly p [1, a + 2, 0]).natDegree := by
          rw [wpoly_natDegree, wpoly_natDegree]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          have h7 : 2 ≤ (p (a + 2)).natDegree := by
            have := hd (a + 2)
            omega
          have h8 := Nat.mul_pos (hd 0) (hd 1)
          calc (p 0).natDegree * (p 1).natDegree < (p 0).natDegree * (p 1).natDegree * 2 := by omega
            _ ≤ (p 0).natDegree * (p 1).natDegree * (p (a + 2)).natDegree := Nat.mul_le_mul_left _ h7
            _ = (p 1).natDegree * ((p (a + 2)).natDegree * (p 0).natDegree) := by ring
        obtain ⟨n, hn⟩ := exists_lt_of_degree (by
          rw [wpoly_lead hd [1, a + 2, 0] (L := [1, a + 2, 0].toFinset) fun x hx => List.mem_toFinset.2 hx]
          exact Finset.prod_pos fun l _ => pow_pos (poly_facts (hf l) (hp l)).2 _) h6
        rw [← wpoly_eval hp, ← wpoly_eval hp] at hn
        exact absurd (Nat.cast_lt.1 hn) (not_lt.2 (h5 n).le)
      obtain ⟨c, b, h4, h5, _⟩ := linear_of_degree_one (hf (a + 2)) (hp (a + 2)) h3
      exact ⟨c, b, h4, fun _ => h5⟩
    · exact ⟨1, 0, le_rfl, fun h => absurd h ha⟩
  choose m c hm hc using hlin
  have h3 : ∀ w : List ℕ, (∀ a ∈ w, a ∈ ruleLetters rs) → ∀ x, wval f (up w) x = linVal m c w x := by
    intro w hw x
    induction w with
    | nil => rfl
    | cons a w ih =>
      show f (a + 2) (wval f (up w) x) = m a * linVal m c w x + c a
      rw [hc a (hw a List.mem_cons_self), ih fun b hb => hw b (List.mem_cons_of_mem _ hb)]
  refine ⟨m, c, hm, fun ρ hρ x => ?_⟩
  rw [← h3 _ (mem_ruleLetters hρ).2, ← h3 _ (mem_ruleLetters hρ).1]
  exact h2 (up ρ.1, up ρ.2) (List.mem_append_left _ (List.mem_map_of_mem (f := fun ρ => (up ρ.1, up ρ.2)) hρ)) x

/-- Linear functions that orient `rs` give polynomials of degree at most two for the enlarged system. -/
theorem degSys_of_linear (h : LinOriented rs) : NatPolyOriented (degSys rs) := by
  obtain ⟨m, c, hm, h⟩ := h
  let K := (ruleLetters rs).toFinset.sup (fun x => m x + c x) + 1
  have hK : ∀ x ∈ ruleLetters rs, m x + c x + 1 ≤ K := fun x hx =>
    Nat.succ_le_succ (Finset.le_sup (f := fun x => m x + c x) (List.mem_toFinset.2 hx))
  let p : ℕ → ℕ[X] := fun
    | 0 => (X + C 1) ^ 2
    | 1 => C K * (X + C 1)
    | x + 2 => C (m x) * X + C (c x)
  let f : ℕ → ℕ → ℕ := fun
    | 0, n => (n + 1) ^ 2
    | 1, n => K * (n + 1)
    | x + 2, n => m x * n + c x
  have hp : (fun a n => (p a).eval n) = f := by
    funext a n
    match a with
    | 0 =>
      show ((X + C 1) ^ 2 : ℕ[X]).eval n = (n + 1) ^ 2
      rw [eval_pow, eval_add, eval_X, eval_C]
    | 1 =>
      show (C K * (X + C 1) : ℕ[X]).eval n = K * (n + 1)
      rw [eval_mul, eval_add, eval_X, eval_C, eval_C]
    | x + 2 =>
      show (C (m x) * X + C (c x) : ℕ[X]).eval n = m x * n + c x
      rw [eval_add, eval_mul, eval_X, eval_C, eval_C]
  refine ⟨p, fun a => ?_, fun ρ hρ x => ?_⟩
  · rw [show (fun n => (p a).eval n) = f a from congrFun hp a]
    intro y z hyz
    match a with
    | 0 => exact Nat.pow_lt_pow_left (Nat.succ_lt_succ hyz) (by omega)
    | 1 => exact Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hyz) (Nat.succ_pos _)
    | x + 2 => exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hyz (hm x)) _
  · rw [hp]
    rcases List.mem_append.1 hρ with h1 | h1
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 h1
      show wval f (up σ.2) x < wval f (up σ.1) x
      rw [wval_up, wval_up]
      show wval (fun a y => m a * y + c a) σ.2 x < wval (fun a y => m a * y + c a) σ.1 x
      rw [wval_linear, wval_linear]
      exact h σ hσ x
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h1
      show K * (m a * (x + 1) ^ 2 + c a + 1) < (K * (x + 1) + 1) ^ 2
      have h2 := hK a ha
      have h3 : 1 ≤ (x + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos x)
      have h4 : m a * (x + 1) ^ 2 + c a + 1 ≤ K * (x + 1) ^ 2 := by
        calc m a * (x + 1) ^ 2 + c a + 1 ≤ m a * (x + 1) ^ 2 + (c a + 1) * (x + 1) ^ 2 := by
              have := Nat.le_mul_of_pos_right (c a + 1) h3
              omega
          _ = (m a + c a + 1) * (x + 1) ^ 2 := by ring
          _ ≤ K * (x + 1) ^ 2 := Nat.mul_le_mul_right _ h2
      calc K * (m a * (x + 1) ^ 2 + c a + 1) ≤ K * (K * (x + 1) ^ 2) := Nat.mul_le_mul_left _ h4
        _ = (K * (x + 1)) ^ 2 := by ring
        _ < (K * (x + 1) + 1) ^ 2 := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)

/-- Strictly monotone polynomials orient the enlarged system if and only if linear functions orient
the system `rs`. The equivalence holds for each class of interpretations between the polynomials with natural
coefficients and the polynomials with real coefficients. -/
theorem degSys_iff {T : Prop} (h1 : NatPolyOriented (degSys rs) → T) (h2 : T → PolyOriented (degSys rs)) :
    T ↔ LinOriented rs :=
  ⟨fun h => linear_of_degSys (h2 h), fun h => h1 (degSys_of_linear h)⟩

end DegreeRules

/-! ## Termination -/

section DegreeTermination

variable {rs : List (List ℕ × List ℕ)}

theorem cnt_up {k : ℕ} (hk : k < 2) (w : List ℕ) : cnt (wt k) (up w) = 0 := by
  refine cnt_zero fun x hx => ?_
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
  exact if_neg (by omega)

theorem invs_up (w : List ℕ) : invs (wt 0) (wt 1) (up w) = 0 := by
  refine invs_zero fun x hx => ?_
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
  exact if_neg (by omega)

theorem down_up (w : List ℕ) : (up w).map (fun a => a - 2) = w := by
  unfold up
  rw [List.map_map]
  exact List.map_id'' (fun a => Nat.add_sub_cancel a 2) w

/-- The enlarged system terminates if `rs` terminates. -/
theorem degSys_terminates (h : StrTerminates rs) : StrTerminates (degSys rs) := by
  let μ : List ℕ → ℕ × List ℕ := fun w => (invs (wt 0) (wt 1) w, w.map fun a => a - 2)
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) fun v u => StrStep rs u v) μ) ?_
    (InvImage.wf μ (WellFounded.prod_lex Nat.lt_wfRel.wf h))
  rintro t s ⟨x, y, ρ, hρ, rfl, rfl⟩
  show Prod.Lex _ _ (μ (x ++ (ρ.2 ++ y))) (μ (x ++ (ρ.1 ++ y)))
  rcases List.mem_append.1 hρ with h1 | h1
  · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 h1
    have h2 : invs (wt 0) (wt 1) (x ++ (up σ.2 ++ y)) = invs (wt 0) (wt 1) (x ++ (up σ.1 ++ y)) := by
      simp only [invs_append, cnt_append, invs_up, cnt_up (Nat.zero_lt_succ 1), cnt_up (Nat.lt_succ_self 1)]
    show Prod.Lex _ _ (invs (wt 0) (wt 1) (x ++ (up σ.2 ++ y)), _) (invs (wt 0) (wt 1) (x ++ (up σ.1 ++ y)), _)
    rw [h2]
    refine Prod.Lex.right _ ⟨x.map fun a => a - 2, y.map fun a => a - 2, σ, hσ, ?_, ?_⟩
    · rw [List.map_append, List.map_append, down_up]
    · rw [List.map_append, List.map_append, down_up]
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 h1
    refine Prod.Lex.left _ _ ?_
    show invs (wt 0) (wt 1) (x ++ ([1, a + 2, 0] ++ y)) < invs (wt 0) (wt 1) (x ++ ([0, 1] ++ y))
    have e1 : invs (wt 0) (wt 1) [1, a + 2, 0] = 0 := by
      simp [invs, cnt, wt]
    have e2 : invs (wt 0) (wt 1) [0, 1] = 1 := by
      simp [invs, cnt, wt]
    have e3 : cnt (wt 0) [1, a + 2, 0] = 1 := by
      simp [cnt, wt]
    have e4 : cnt (wt 1) [1, a + 2, 0] = 1 := by
      simp [cnt, wt]
    have e5 : cnt (wt 0) [0, 1] = 1 := by
      simp [cnt, wt]
    have e6 : cnt (wt 1) [0, 1] = 1 := by
      simp [cnt, wt]
    simp only [invs_append, cnt_append, e1, e2, e3, e4, e5, e6]
    omega

end DegreeTermination

/-! ## No algorithm -/

section DegreeUndecidable

theorem up_primrec : Primrec up :=
  Primrec.list_map Primrec.id (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)).to₂

theorem ruleLetters_primrec : Primrec ruleLetters :=
  Primrec.list_flatMap Primrec.id
    (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

theorem degRule_primrec : Primrec degRule :=
  Primrec.pair (Primrec.const [0, 1]) (Primrec.list_cons.comp (Primrec.const 1)
    (Primrec.list_cons.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const [0])))

theorem degSys_primrec : Primrec degSys :=
  Primrec.list_append.comp
    (Primrec.list_map Primrec.id (Primrec.pair (up_primrec.comp (Primrec.fst.comp Primrec.snd))
      (up_primrec.comp (Primrec.snd.comp Primrec.snd))).to₂)
    (Primrec.list_map ruleLetters_primrec (degRule_primrec.comp Primrec.snd).to₂)

/-- The hypothesis is Matiyasevich's theorem. No computable function decides, for the finite
terminating string rewriting systems, if strictly monotone polynomials over the natural numbers orient all
rules. The class `X` of the orientable systems is arbitrary between the polynomials with natural coefficients
and the polynomials with real coefficients. -/
theorem not_computable_strings_poly (matiyasevich : ¬ ComputablePred (SolvablePos ℕ))
    {X : List (List ℕ × List ℕ) → Prop} (h1 : ∀ rs, NatPolyOriented rs → X rs)
    (h2 : ∀ rs, X rs → PolyOriented rs) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ rs, StrTerminates rs → (f rs = true ↔ X rs) := by
  rintro ⟨f, hf, h⟩
  refine not_computable_linear matiyasevich ⟨fun rs => f (degSys rs), hf.comp degSys_primrec.to_comp,
    fun rs hrs => ?_⟩
  show f (degSys rs) = true ↔ LinOriented rs
  rw [h _ (degSys_terminates hrs)]
  exact degSys_iff (h1 _) (h2 _)

end DegreeUndecidable

end ObservationBoundary.Meta.MatrixTermination
