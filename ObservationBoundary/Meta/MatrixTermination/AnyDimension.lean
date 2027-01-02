/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.OneRule
import ObservationBoundary.Meta.MatrixTermination.FiniteQuotient

set_option autoImplicit false

/-!
# Matrix interpretations of some dimension and finite quotients of groups

For a finite list of relators and a word `h` in the generators of a group the file gives a finite list of
equations between sums of words. The rule of these equations is oriented by a matrix interpretation of some
dimension if and only if `h` survives in some finite quotient of the group. This holds for every
coefficient semiring, so also for the nonnegative real numbers, and one direction gives a monotone
interpretation with entries `0`, `1` and `2`.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## The equations of a presentation and a word -/

/-- The two sums of words with `(s₁ - 1) ⋯ (sₖ - 1) = pos - neg`. -/
def expand : List ℕ → List (List ℕ) × List (List ℕ)
  | [] => ([[]], [])
  | s :: w => ((expand w).1.map (s :: ·) ++ (expand w).2, (expand w).2.map (s :: ·) ++ (expand w).1)

/-- The equation `(s₁ - 1) ⋯ (sₖ - 1) = 1`. -/
def oneW (w : List ℕ) : Equation ℕ := ((expand w).1, [] :: (expand w).2)

/-- The equation `(s₁ - 1) ⋯ (sₖ - 1) = 0`. -/
def nulW (w : List ℕ) : Equation ℕ := expand w

/-- The name of a letter. The names `0`, `1`, `2` belong to the three colours. -/
def letter (l : ℕ × Bool) : ℕ := 2 * l.1 + (if l.2 then 3 else 4)

/-- The generators in a list of relators and a word. -/
def gens (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) : List ℕ := (p.1.flatten ++ p.2).map Prod.fst

/-- The names in the equations. -/
def groupNames (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) : List ℕ :=
  [0, 1, 2] ++ (gens p).flatMap fun i => [letter (i, true), letter (i, false)]

/-- The three colours have the sum one. -/
def colourE : Equation ℕ := ([[0], [1], [2]], [[], [], [], []])

/-- The equations of the relators and the word `h`: three matrices `c₀ + c₁ + c₂ = 1` with
`c h c = 0` for each of them, inverse matrices for each generator, and one equation for each relator. -/
def groupEqs (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) : List (Equation ℕ) :=
  colourE :: ([0, 1, 2].map fun c => nulW (c :: (p.2.map letter ++ [c]))) ++
    (gens p).flatMap (fun i => [oneW [letter (i, true), letter (i, false)],
      oneW [letter (i, false), letter (i, true)]]) ++ p.1.map fun r => oneW (r.map letter)

theorem expand_fst_ne (w : List ℕ) : (expand w).1 ≠ [] := by
  induction w with
  | nil => exact List.cons_ne_nil _ _
  | cons s w ih =>
    intro h
    exact ih (List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1)

theorem groupEqs_nonempty (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) :
    ∀ e ∈ groupEqs p, e.1 ≠ [] ∧ e.2 ≠ [] := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_append.1 he with he | he
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
      · obtain ⟨c, _, rfl⟩ := List.mem_map.1 he
        refine ⟨expand_fst_ne _, fun h => ?_⟩
        exact expand_fst_ne _ (List.append_eq_nil_iff.1 h).2
    · obtain ⟨i, _, he⟩ := List.mem_flatMap.1 he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨expand_fst_ne _, List.cons_ne_nil _ _⟩
      · rw [List.mem_singleton] at he
        subst he
        exact ⟨expand_fst_ne _, List.cons_ne_nil _ _⟩
  · obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
    exact ⟨expand_fst_ne _, List.cons_ne_nil _ _⟩

/-! ## From an orientation to invertible matrices -/

section Ring

variable {K : Type*} [Field K] {D : ℕ}

/-- Three matrices with square zero whose sum is a unit `F` of the ring behind `F` force `F = 0`. -/
theorem three_squares (h2 : (2 : K) ≠ 0) {F x y z : Matrix (Fin D) (Fin D) K} (hx : x * x = 0)
    (hy : y * y = 0) (hz : z * z = 0) (hxF : x * F = x) (hFx : F * x = x) (hyF : y * F = y)
    (hFy : F * y = y) (hF : F * F = F) (hsum : x + y + z = F) : F = 0 := by
  have hz' : z = F - x - y := by rw [← hsum]; abel
  have e0 : F - x - x - y - y + x * y + y * x = 0 := by
    have e1 : z * z = F - x - x - y - y + x * y + y * x := by
      rw [hz']
      calc (F - x - y) * (F - x - y) = F * F - F * x - F * y - x * F + x * x + x * y - y * F + y * x +
            y * y := by noncomm_ring
        _ = _ := by rw [hF, hFx, hFy, hxF, hyF, hx, hy]; abel
    rw [← e1, hz]
  have cancel : ∀ M : Matrix (Fin D) (Fin D) K, M + M = 0 → M = 0 := by
    intro M hM
    have h3 : (2 : K) • M = 0 := by rw [two_smul, hM]
    exact (smul_eq_zero.1 h3).resolve_left h2
  have side : ∀ a b : Matrix (Fin D) (Fin D) K, a * a = 0 → b * b = 0 → a * F = a →
      F - a - a - b - b + a * b + b * a = 0 → a = 0 := by
    intro a b ha hb haF h
    have e1 : a - (a * b + a * b) + a * b * a = 0 := by
      calc a - (a * b + a * b) + a * b * a = a * F - a * a - a * a - a * b - a * b + a * a * b +
            a * b * a := by rw [haF, ha]; simp only [zero_mul]; abel
        _ = a * (F - a - a - b - b + a * b + b * a) := by noncomm_ring
        _ = 0 := by rw [h, mul_zero]
    have e2 : a * b * a = 0 := by
      have e3 : a * b * a + a * b * a = 0 := by
        calc a * b * a + a * b * a = a * a + a * b * (a * a) -
              (a - (a * b + a * b) + a * b * a) * a := by noncomm_ring
          _ = 0 := by rw [e1, ha, mul_zero, zero_mul, add_zero, sub_zero]
      exact cancel _ e3
    have e4 : a = a * b + a * b := by
      rw [e2, add_zero] at e1
      exact sub_eq_zero.1 e1
    have e5 : a * b = 0 := by
      have e6 : a * b = a * (b * b) + a * (b * b) := by
        calc a * b = (a * b + a * b) * b := by rw [← e4]
          _ = _ := by noncomm_ring
      rw [e6, hb, mul_zero, add_zero]
    rw [e4, e5, add_zero]
  have hx0 : x = 0 := side x y hx hy hxF e0
  have hy0 : y = 0 := side y x hy hx hyF (by rw [← e0]; abel)
  have hzF : z = F := by rw [hz', hx0, hy0, sub_zero, sub_zero]
  rw [← hF, ← hzF, hz]

variable {F : Matrix (Fin D) (Fin D) K} {a : ℕ → Matrix (Fin D) (Fin D) K}

/-- The matrix of a symbol on the row space of `F`, and the identity on the complement: `F a - 2 F + 1`. -/
def corner (F : Matrix (Fin D) (Fin D) K) (a : ℕ → Matrix (Fin D) (Fin D) K) (s : ℕ) :
    Matrix (Fin D) (Fin D) K := F * a s - F - F + 1

theorem front_corner (hF : F * F = F) (s : ℕ) : F * corner F a s = F * a s - F := by
  calc F * corner F a s = F * F * a s - F * F - F * F + F := by unfold corner; noncomm_ring
    _ = F * a s - F := by rw [hF]; abel

theorem compl_corner (hF : F * F = F) (s : ℕ) : (1 - F) * corner F a s = 1 - F := by
  calc (1 - F) * corner F a s = F * a s - F * F * a s - F + F * F - F + F * F + 1 - F := by
        unfold corner; noncomm_ring
    _ = 1 - F := by rw [hF]; abel

theorem compl_word (hF : F * F = F) (w : List ℕ) :
    (1 - F) * matW (corner F a) w = 1 - F := by
  induction w with
  | nil => exact mul_one _
  | cons s w ih =>
    show (1 - F) * (corner F a s * matW (corner F a) w) = _
    rw [← mul_assoc, compl_corner hF, ih]

theorem front_word (hF : F * F = F) {w : List ℕ} (hw : ∀ s ∈ w, F * a s * F = F * a s) :
    F * matW (corner F a) w * F = F * matW (corner F a) w := by
  induction w with
  | nil =>
    show F * 1 * F = F * 1
    rw [mul_one, hF]
  | cons s w ih =>
    have ih' := ih fun s hs => hw s (List.mem_cons_of_mem _ hs)
    have hs := hw s List.mem_cons_self
    have e1 : F * corner F a s = F * corner F a s * F := by
      rw [front_corner hF, sub_mul, hs, hF]
    show F * (corner F a s * matW (corner F a) w) * F = F * (corner F a s * matW (corner F a) w)
    rw [← mul_assoc, e1, mul_assoc (F * corner F a s), mul_assoc (F * corner F a s), ih']

/-- The two sums of `expand` behind `F` differ by the product of the matrices `corner`. -/
theorem front_expand (hF : F * F = F) {w : List ℕ} (hw : ∀ s ∈ w, F * a s * F = F * a s) :
    F * sumW a (expand w).1 - F * sumW a (expand w).2 = F * matW (corner F a) w := by
  have cons_sum : ∀ (s : ℕ) (ws : List (List ℕ)), sumW a (ws.map (s :: ·)) = a s * sumW a ws := by
    intro s ws
    induction ws with
    | nil => exact (mul_zero _).symm
    | cons v ws ih =>
      show matW a (s :: v) + sumW a (ws.map (s :: ·)) = a s * (matW a v + sumW a ws)
      rw [ih, mul_add]
      rfl
  have append_sum : ∀ u v : List (List ℕ), sumW a (u ++ v) = sumW a u + sumW a v := by
    intro u v
    unfold sumW
    rw [List.map_append, List.sum_append]
  induction w with
  | nil =>
    show F * (1 + 0) - F * 0 = F * 1
    rw [add_zero, mul_zero, sub_zero]
  | cons s w ih =>
    have ih' := ih fun s hs => hw s (List.mem_cons_of_mem _ hs)
    have hs := hw s List.mem_cons_self
    show F * sumW a ((expand w).1.map (s :: ·) ++ (expand w).2) -
      F * sumW a ((expand w).2.map (s :: ·) ++ (expand w).1) =
        F * (corner F a s * matW (corner F a) w)
    rw [append_sum, append_sum, cons_sum, cons_sum]
    generalize sumW a (expand w).1 = p at ih' ⊢
    generalize sumW a (expand w).2 = q at ih' ⊢
    have e1 : F * corner F a s = F * corner F a s * F := by
      rw [front_corner hF, sub_mul, hs, hF]
    rw [← mul_assoc, e1, mul_assoc (F * corner F a s), ← ih', front_corner hF]
    calc F * (a s * p + q) - F * (a s * q + p) = F * a s * p - F * a s * q - (F * p - F * q) := by
          noncomm_ring
      _ = F * a s * F * p - F * a s * F * q - (F * F * p - F * F * q) := by rw [hs, hF]
      _ = (F * a s - F) * (F * p - F * q) := by noncomm_ring

/-- Let `F` be a matrix with `F F = F` and a nonzero entry, and let the equations of the relators
and `h` hold behind `F`. Then invertible matrices for the generators give every relator the value one and
`h` another value. -/
theorem survives_of_front (h2 : (2 : K) ≠ 0) (hF : F * F = F) (hF0 : F ≠ 0)
    {rs : List (List (ℕ × Bool))} {h : List (ℕ × Bool)}
    (hc : ∀ s ∈ groupNames (rs, h), F * a s * F = F * a s)
    (he : ∀ e ∈ groupEqs (rs, h), F * sumW a e.1 = F * sumW a e.2) : Survives (rs, h) := by
  classical
  have nil_sum : ∀ ws : List (List ℕ), sumW a ([] :: ws) = 1 + sumW a ws := fun _ => rfl
  -- an equation with the right side one gives the value one
  have hone : ∀ w : List ℕ, (∀ s ∈ w, s ∈ groupNames (rs, h)) → oneW w ∈ groupEqs (rs, h) →
      matW (corner F a) w = 1 := by
    intro w hw hmem
    have e1 := front_expand hF (a := a) fun s hs => hc s (hw s hs)
    have e2 : F * sumW a (expand w).1 = F * (1 + sumW a (expand w).2) := by
      have := he _ hmem
      rwa [show (oneW w).2 = [] :: (expand w).2 from rfl, nil_sum] at this
    rw [e2, mul_add, mul_one, add_sub_cancel_right] at e1
    calc matW (corner F a) w = F * matW (corner F a) w + (1 - F) * matW (corner F a) w := by
          noncomm_ring
      _ = 1 := by rw [← e1, compl_word hF]; abel
  have mem_gen : ∀ i ∈ gens (rs, h), ∀ b, letter (i, b) ∈ groupNames (rs, h) := by
    intro i hi b
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨i, hi, ?_⟩)
    cases b
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self
  have hinv : ∀ i ∈ gens (rs, h),
      corner F a (letter (i, true)) * corner F a (letter (i, false)) = 1 ∧
        corner F a (letter (i, false)) * corner F a (letter (i, true)) = 1 := by
    intro i hi
    have m1 : oneW [letter (i, true), letter (i, false)] ∈ groupEqs (rs, h) :=
      List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨i, hi, List.mem_cons_self⟩))
    have m2 : oneW [letter (i, false), letter (i, true)] ∈ groupEqs (rs, h) :=
      List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩))
    have hmem : ∀ b c, ∀ s ∈ [letter (i, b), letter (i, c)], s ∈ groupNames (rs, h) := by
      intro b c s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact mem_gen i hi b
      · rw [List.mem_singleton] at hs
        exact hs ▸ mem_gen i hi c
    have e1 := hone _ (hmem true false) m1
    have e2 := hone _ (hmem false true) m2
    constructor
    · simpa [matW] using e1
    · simpa [matW] using e2
  -- the invertible matrices
  let g : ℕ → (Matrix (Fin D) (Fin D) K)ˣ := fun i =>
    if hi : i ∈ gens (rs, h) then
      ⟨corner F a (letter (i, true)), corner F a (letter (i, false)), (hinv i hi).1, (hinv i hi).2⟩
    else 1
  have hg : ∀ i, ∀ hi : i ∈ gens (rs, h), g i =
      ⟨corner F a (letter (i, true)), corner F a (letter (i, false)), (hinv i hi).1, (hinv i hi).2⟩ :=
    fun i hi => dif_pos hi
  have hval : ∀ w : List (ℕ × Bool), (∀ l ∈ w, l.1 ∈ gens (rs, h)) →
      (evalG g w).val = matW (corner F a) (w.map letter) := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons l w ih =>
      intro hw
      rw [evalG_cons, Units.val_mul, ih fun l hl => hw l (List.mem_cons_of_mem _ hl)]
      show _ = corner F a (letter l) * matW (corner F a) (w.map letter)
      congr 1
      obtain ⟨i, b⟩ := l
      have hi := hw (i, b) List.mem_cons_self
      cases b
      · show ((g i)⁻¹).val = _
        rw [hg i hi]
        rfl
      · show (g i).val = _
        rw [hg i hi]
  have mem_rel : ∀ r ∈ rs, ∀ l ∈ r, l.1 ∈ gens (rs, h) := fun r hr l hl =>
    List.mem_map.2 ⟨l, List.mem_append_left _ (List.mem_flatten.2 ⟨r, hr, hl⟩), rfl⟩
  have mem_h : ∀ l ∈ h, l.1 ∈ gens (rs, h) := fun l hl =>
    List.mem_map.2 ⟨l, List.mem_append_right _ hl, rfl⟩
  have mem_word : ∀ w : List (ℕ × Bool), (∀ l ∈ w, l.1 ∈ gens (rs, h)) →
      ∀ s ∈ w.map letter, s ∈ groupNames (rs, h) := by
    intro w hw s hs
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hs
    exact mem_gen l.1 (hw l hl) l.2
  refine survives_of_matrices (g := g) (gens (rs, h)).toFinset
    (fun i hi => dif_neg fun h1 => hi (List.mem_toFinset.2 h1)) (fun r hr => ?_) fun h1 => ?_
  · refine Units.ext ?_
    rw [hval r (mem_rel r hr)]
    exact hone _ (mem_word r (mem_rel r hr))
      (List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩))
  · -- the word `h` with the value one makes the three colours nilpotent
    have hh1 : matW (corner F a) (h.map letter) = 1 := by
      rw [← hval h mem_h, h1]
      rfl
    have cmem : ∀ c ∈ [0, 1, 2], c ∈ groupNames (rs, h) := fun c hc' => List.mem_append_left _ hc'
    have hsq : ∀ c ∈ [0, 1, 2], (F * corner F a c) * (F * corner F a c) = 0 := by
      intro c hc'
      have hcol := hc c (cmem c hc')
      have m1 : nulW (c :: (h.map letter ++ [c])) ∈ groupEqs (rs, h) :=
        List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_map.2 ⟨c, hc', rfl⟩)))
      have e1 := front_expand hF (a := a) (w := c :: (h.map letter ++ [c])) fun s hs => by
        rcases List.mem_cons.1 hs with rfl | hs
        · exact hcol
        · rcases List.mem_append.1 hs with hs | hs
          · exact hc s (mem_word h mem_h s hs)
          · rw [List.mem_singleton] at hs
            exact hs ▸ hcol
      rw [show expand (c :: (h.map letter ++ [c])) = nulW (c :: (h.map letter ++ [c])) from rfl,
        he _ m1, sub_self] at e1
      have e2 : matW (corner F a) (c :: (h.map letter ++ [c])) =
          corner F a c * corner F a c := by
        unfold matW at hh1 ⊢
        rw [List.map_cons, List.prod_cons, List.map_append, List.prod_append, hh1, one_mul,
          List.map_singleton, List.prod_singleton]
      rw [e2] at e1
      have e3 : F * corner F a c * F = F * corner F a c := by
        rw [front_corner hF, sub_mul, hcol, hF]
      rw [← mul_assoc, e3, mul_assoc, ← e1]
    have hright : ∀ c ∈ [0, 1, 2], F * corner F a c * F = F * corner F a c := by
      intro c hc'
      rw [front_corner hF, sub_mul, hc c (cmem c hc'), hF]
    have hleft : ∀ c, F * (F * corner F a c) = F * corner F a c := by
      intro c
      rw [← mul_assoc, hF]
    have hsum : F * corner F a 0 + F * corner F a 1 + F * corner F a 2 = F := by
      have m1 : colourE ∈ groupEqs (rs, h) :=
        List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
      have e1 := he _ m1
      have e2 : sumW a colourE.1 = a 0 + a 1 + a 2 := by
        simp [sumW, matW, colourE, add_assoc]
      have e3 : sumW a colourE.2 = 1 + 1 + 1 + 1 := by
        simp [sumW, matW, colourE, add_assoc]
      rw [e2, e3] at e1
      rw [front_corner hF, front_corner hF, front_corner hF]
      calc F * a 0 - F + (F * a 1 - F) + (F * a 2 - F) = F * (a 0 + a 1 + a 2) - F - F - F := by
            noncomm_ring
        _ = F := by rw [e1]; noncomm_ring
    exact hF0 (three_squares h2 (hsq 0 (by simp)) (hsq 1 (by simp)) (hsq 2 (by simp))
      (hright 0 (by simp)) (hleft 0) (hright 1 (by simp)) (hleft 1) hF hsum)

end Ring

/-! ## From a finite group to an orientation -/

section Permutations

variable {R : Type*} [CommSemiring R] {D : ℕ}

/-- The matrix of a permutation. -/
def permM : Equiv.Perm (Fin D) →* Matrix (Fin D) (Fin D) R where
  toFun σ := Matrix.of fun i j => if σ j = i then 1 else 0
  map_one' := by
    ext i j
    show (if j = i then (1 : R) else 0) = _
    rw [Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  map_mul' σ τ := by
    ext i j
    show (if σ (τ j) = i then (1 : R) else 0) =
      ∑ k, (if σ k = i then (1 : R) else 0) * if τ j = k then 1 else 0
    rw [Finset.sum_eq_single (τ j)]
    · rw [if_pos rfl, mul_one]
    · intro k _ hk
      rw [if_neg (Ne.symm hk), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Three colours. A permutation without a fixed point has a colouring with three colours such
that no point has the colour of its image. -/
theorem exists_colouring {X : Type*} [Finite X] (σ : Equiv.Perm X) (hσ : ∀ x, σ x ≠ x) :
    ∃ χ : X → Fin 3, ∀ x, χ (σ x) ≠ χ x := by
  classical
  haveI := Fintype.ofFinite X
  suffices h : ∀ s : Finset X, ∃ χ : X → Fin 3, ∀ x ∈ s, σ x ∈ s → χ (σ x) ≠ χ x by
    obtain ⟨χ, hχ⟩ := h Finset.univ
    exact ⟨χ, fun x => hχ x (Finset.mem_univ _) (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s ha ih =>
    obtain ⟨χ, hχ⟩ := ih
    have h3 : ∀ u v : Fin 3, ∃ c, c ≠ u ∧ c ≠ v := by decide
    obtain ⟨c, hc1, hc2⟩ := h3 (χ (σ a)) (χ (σ.symm a))
    refine ⟨Function.update χ a c, fun x hx hx' => ?_⟩
    by_cases hxa : x = a
    · subst hxa
      rw [Function.update_self, Function.update_of_ne (hσ x)]
      exact Ne.symm hc1
    · have hxs : x ∈ s := (Finset.mem_insert.1 hx).resolve_left hxa
      by_cases hsa : σ x = a
      · rw [hsa, Function.update_self, Function.update_of_ne hxa]
        have h4 : x = σ.symm a := by rw [← hsa, Equiv.symm_apply_apply]
        rw [h4]
        exact hc2
      · rw [Function.update_of_ne hsa, Function.update_of_ne hxa]
        exact hχ x hxs ((Finset.mem_insert.1 hx').resolve_left hsa)

/-- The matrix of a colour. -/
def colM (χ : Fin D → Fin 3) (c : Fin 3) : Matrix (Fin D) (Fin D) R :=
  Matrix.diagonal fun i => if χ i = c then 1 else 0

/-- The matrices of the letters: a colour for `0`, `1`, `2`, and the matrix of a permutation for a
generator or its inverse. -/
def barM (χ : Fin D → Fin 3) (g : ℕ → Equiv.Perm (Fin D)) (n : ℕ) : Matrix (Fin D) (Fin D) R :=
  if n = 0 then colM χ 0 else if n = 1 then colM χ 1 else if n = 2 then colM χ 2 else
    if n % 2 = 1 then permM (g ((n - 3) / 2)) else permM (g ((n - 4) / 2))⁻¹

theorem barM_letter (χ : Fin D → Fin 3) (g : ℕ → Equiv.Perm (Fin D)) (l : ℕ × Bool) :
    (barM χ g (letter l) : Matrix (Fin D) (Fin D) R) =
      permM (if l.2 then g l.1 else (g l.1)⁻¹) := by
  obtain ⟨i, b⟩ := l
  cases b
  · have h1 : letter (i, false) = 2 * i + 4 := rfl
    have h2 : (2 * i + 4 - 4) / 2 = i := by omega
    unfold barM
    rw [h1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), h2]
    rfl
  · have h1 : letter (i, true) = 2 * i + 3 := rfl
    have h2 : (2 * i + 3 - 3) / 2 = i := by omega
    unfold barM
    rw [h1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), h2]
    rfl

theorem barM_word (χ : Fin D → Fin 3) (g : ℕ → Equiv.Perm (Fin D)) (w : List (ℕ × Bool)) :
    (matW (barM χ g) (w.map letter) : Matrix (Fin D) (Fin D) R) = permM (evalG g w) := by
  induction w with
  | nil => exact (map_one permM).symm
  | cons l w ih =>
    show barM χ g (letter l) * matW (barM χ g) (w.map letter) = _
    rw [ih, barM_letter, evalG_cons, map_mul]

/-- The two sums of `expand` differ by the product of the matrices, for matrices of the form `1 + b`. -/
theorem sum_expand (b : ℕ → Matrix (Fin D) (Fin D) R) (w : List ℕ) :
    sumW (fun s => 1 + b s) (expand w).1 = sumW (fun s => 1 + b s) (expand w).2 + matW b w := by
  have cons_sum : ∀ (s : ℕ) (ws : List (List ℕ)), sumW (fun s => 1 + b s) (ws.map (s :: ·)) =
      (1 + b s) * sumW (fun s => 1 + b s) ws := by
    intro s ws
    induction ws with
    | nil => exact (mul_zero _).symm
    | cons v ws ih =>
      show (1 + b s) * matW (fun s => 1 + b s) v + sumW (fun s => 1 + b s) (ws.map (s :: ·)) =
        (1 + b s) * (matW (fun s => 1 + b s) v + sumW (fun s => 1 + b s) ws)
      rw [ih, mul_add]
  have append_sum : ∀ u v : List (List ℕ), sumW (fun s => 1 + b s) (u ++ v) =
      sumW (fun s => 1 + b s) u + sumW (fun s => 1 + b s) v := by
    intro u v
    unfold sumW
    rw [List.map_append, List.sum_append]
  induction w with
  | nil =>
    show (1 : Matrix (Fin D) (Fin D) R) + 0 = 0 + 1
    rw [add_zero, zero_add]
  | cons s w ih =>
    show sumW _ ((expand w).1.map (s :: ·) ++ (expand w).2) =
      sumW _ ((expand w).2.map (s :: ·) ++ (expand w).1) + b s * matW b w
    rw [append_sum, append_sum, cons_sum, cons_sum, ih]
    simp only [add_mul, mul_add, one_mul]
    abel

/-- A finite group with relators one and `h` not one gives matrices `1 + b s` that solve the
equations, with every `b s` a colour or a permutation. -/
theorem solution_of_group (χ : Fin D → Fin 3) (g : ℕ → Equiv.Perm (Fin D))
    {rs : List (List (ℕ × Bool))} {h : List (ℕ × Bool)} (hr : ∀ r ∈ rs, evalG g r = 1)
    (hχ : ∀ i, χ (evalG g h i) ≠ χ i) :
    ∀ e ∈ groupEqs (rs, h), sumW (fun s => 1 + (barM χ g s : Matrix (Fin D) (Fin D) R)) e.1 =
      sumW (fun s => 1 + (barM χ g s : Matrix (Fin D) (Fin D) R)) e.2 := by
  have hone : ∀ w : List ℕ, matW (barM χ g : ℕ → Matrix (Fin D) (Fin D) R) w = 1 →
      sumW (fun s => 1 + (barM χ g s : Matrix (Fin D) (Fin D) R)) (oneW w).1 =
        sumW (fun s => 1 + (barM χ g s : Matrix (Fin D) (Fin D) R)) (oneW w).2 := by
    intro w hw
    show sumW _ (expand w).1 = 1 + sumW _ (expand w).2
    rw [sum_expand, hw, add_comm]
  have hpair : ∀ i b, matW (barM χ g : ℕ → Matrix (Fin D) (Fin D) R)
      [letter (i, b), letter (i, !b)] = 1 := by
    intro i b
    have h1 := barM_word (R := R) χ g [(i, b), (i, !b)]
    have h2 : evalG g [(i, b), (i, !b)] = 1 := by
      cases b <;> simp [evalG]
    rw [h2, map_one] at h1
    exact h1
  intro e he
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_append.1 he with he | he
    · rcases List.mem_cons.1 he with rfl | he
      · have hcol : (colM χ 0 + colM χ 1 + colM χ 2 : Matrix (Fin D) (Fin D) R) = 1 := by
          unfold colM
          have h3 : ∀ c : Fin 3, ((if c = 0 then (1 : R) else 0) + if c = 1 then 1 else 0) +
              (if c = 2 then 1 else 0) = 1 := by
            intro c
            fin_cases c <;> simp
          rw [Matrix.diagonal_add, Matrix.diagonal_add, ← Matrix.diagonal_one]
          exact congrArg Matrix.diagonal (funext fun i => h3 (χ i))
        have e1 : sumW (fun s => 1 + (barM χ g s : Matrix (Fin D) (Fin D) R)) colourE.1 =
            (1 + colM χ 0) + (1 + colM χ 1) + (1 + colM χ 2) := by
          simp [sumW, matW, colourE, barM, add_assoc]
        have e2 : sumW (fun s => 1 + (barM χ g s : Matrix (Fin D) (Fin D) R)) colourE.2 =
            1 + 1 + 1 + 1 := by
          simp [sumW, matW, colourE, add_assoc]
        rw [e1, e2]
        calc (1 + colM χ 0) + (1 + colM χ 1) + (1 + colM χ 2) =
              1 + 1 + 1 + (colM χ 0 + colM χ 1 + colM χ 2 : Matrix (Fin D) (Fin D) R) := by abel
          _ = _ := by rw [hcol]
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
        show sumW _ (expand _).1 = sumW _ (expand _).2
        rw [sum_expand]
        have hz : ∀ d : Fin 3, (colM χ d * (permM (evalG g h) * colM χ d) :
            Matrix (Fin D) (Fin D) R) = 0 := by
          intro d
          ext i j
          unfold colM
          rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply]
          show (if χ i = d then (1 : R) else 0) *
            ((if evalG g h j = i then 1 else 0) * if χ j = d then 1 else 0) = 0
          by_cases h1 : evalG g h j = i
          · by_cases h2 : χ j = d
            · have h3 : χ i ≠ d := by
                rw [← h1, ← h2]
                exact hχ j
              rw [if_neg h3, zero_mul]
            · rw [if_neg h2, mul_zero, mul_zero]
          · rw [if_neg h1, zero_mul, mul_zero]
        have hw : ∀ d : Fin 3, barM χ g c = (colM χ d : Matrix (Fin D) (Fin D) R) →
            matW (barM χ g : ℕ → Matrix (Fin D) (Fin D) R) (c :: (h.map letter ++ [c])) = 0 := by
          intro d hd
          unfold matW
          rw [List.map_cons, List.prod_cons, List.map_append, List.prod_append, List.map_singleton,
            List.prod_singleton, hd]
          have h4 := barM_word (R := R) χ g h
          unfold matW at h4
          rw [h4, hz]
        have h5 : matW (barM χ g : ℕ → Matrix (Fin D) (Fin D) R) (c :: (h.map letter ++ [c])) = 0 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl
          · exact hw 0 rfl
          · exact hw 1 rfl
          · exact hw 2 rfl
        rw [h5, add_zero]
    · obtain ⟨i, _, he⟩ := List.mem_flatMap.1 he
      rcases List.mem_cons.1 he with rfl | he
      · exact hone _ (hpair i true)
      · rw [List.mem_singleton] at he
        subst he
        exact hone _ (hpair i false)
  · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 he
    refine hone _ ?_
    rw [barM_word, hr r hr', map_one]

end Permutations

/-! ## The equivalence -/

section Equivalence

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [CanonicallyOrderedAdd R]

/-- An orientation gives a finite quotient. An orientation by a matrix interpretation of any
dimension over `R` shows that `h` survives in a finite quotient. -/
theorem survives_of_orients [Archimedean R] {K : Type*} [Field K] (φ : R →+* K)
    (hφ : Function.Injective φ) {D : ℕ} {J : Set (Fin D)} {δ : R} (hδ : 0 < δ)
    {p : List (List (ℕ × Bool)) × List (ℕ × Bool)} {I : Interpretation R (sig ℕ) D}
    (h : I.Orients J δ (ruleTL (groupNames p) (groupEqs p)) (ruleTR (groupNames p) (groupEqs p))) :
    Survives p := by
  obtain ⟨rs, w⟩ := p
  obtain ⟨F, ⟨r, s, hrs⟩, hF, hc, he⟩ := front_of_orients hδ h
  let T : Matrix (Fin D) (Fin D) R →+* Matrix (Fin D) (Fin D) K := φ.mapMatrix
  have hsum : ∀ ws : List (List ℕ), T (sumW (fun s => matU I (2 * s)) ws) =
      sumW (fun s => T (matU I (2 * s))) ws := by
    intro ws
    unfold sumW matW
    rw [map_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    show T ((v.map fun s => matU I (2 * s)).prod) = _
    rw [map_list_prod, List.map_map]
    rfl
  have h2 : (2 : K) ≠ 0 := by
    have h3 : (2 : R) ≠ 0 := two_ne_zero
    exact fun h4 => h3 (hφ (by rw [map_ofNat, h4, map_zero]))
  refine survives_of_front (F := T F) (a := fun s => T (matU I (2 * s))) h2 ?_ ?_ (fun s hs => ?_)
    fun e he' => ?_
  · rw [← map_mul, hF]
  · intro h0
    exact hrs (hφ ((congrFun (congrFun h0 r) s).trans (map_zero φ).symm))
  · rw [← map_mul, ← map_mul, hc s hs]
  · rw [← hsum, ← hsum, ← map_mul, ← map_mul, he e he']

omit [IsStrictOrderedRing R] in
theorem barM_le_one {D : ℕ} (χ : Fin D → Fin 3) (g : ℕ → Equiv.Perm (Fin D)) (n : ℕ) (i k : Fin D) :
    (barM χ g n : Matrix (Fin D) (Fin D) R) i k ≤ 1 := by
  have hcol : ∀ c, (colM χ c : Matrix (Fin D) (Fin D) R) i k ≤ 1 := by
    intro c
    unfold colM
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact le_rfl
    · exact zero_le _
    · exact zero_le _
  have hperm : ∀ σ : Equiv.Perm (Fin D), (permM σ : Matrix (Fin D) (Fin D) R) i k ≤ 1 := by
    intro σ
    show (if σ k = i then (1 : R) else 0) ≤ 1
    split_ifs
    · exact le_rfl
    · exact zero_le _
  unfold barM
  split_ifs
  · exact hcol 0
  · exact hcol 1
  · exact hcol 2
  · exact hperm _
  · exact hperm _

/-- The entries of the interpretation of a solution with entries at most two. -/
theorem solI_entries {U : Type} {D : ℕ} {μ : U → Matrix (Fin D) (Fin D) R}
    (hμ : ∀ s i k, μ s i k ≤ 2) (δ : R) (j : Fin D) :
    (∀ s p i k, (solI μ δ j).mat s p i k ≤ 2) ∧ ∀ s i, (solI μ δ j).const s i ≤ δ := by
  have h1 : ∀ i k, (1 : Matrix (Fin D) (Fin D) R) i k ≤ 2 := by
    intro i k
    rw [Matrix.one_apply]
    split_ifs
    · exact one_le_two
    · exact zero_le _
  refine ⟨fun s p i k => ?_, fun s i => ?_⟩
  · cases s with
    | o => exact (show Fin 0 from p).elim0
    | z => exact (show Fin 0 from p).elim0
    | a => exact h1 i k
    | b => exact h1 i k
    | u s => exact hμ s i k
  · cases s with
    | o =>
      show (Pi.single j δ : Fin D → R) i ≤ δ
      by_cases hi : i = j
      · subst hi
        rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hi]
        exact zero_le _
    | z => exact zero_le _
    | a => exact zero_le _
    | b => exact zero_le _
    | u s => exact zero_le _

/-- A finite quotient gives an orientation. If `h` survives in a finite quotient, then for some
dimension `D` with a coordinate and for every nonempty `J` and every step `δ` a monotone interpretation of
dimension `D` orients the rule. Its matrices have entries at most two and its vectors entries at most
`δ`. -/
theorem orients_of_survives {p : List (List (ℕ × Bool)) × List (ℕ × Bool)} (hp : Survives p) :
    ∃ D : ℕ, 0 < D ∧ ∀ (J : Set (Fin D)), J.Nonempty → ∀ δ : R,
      ∃ I : Interpretation R (sig ℕ) D, I.IsMonotone J ∧
        ((∀ s q i k, I.mat s q i k ≤ 2) ∧ ∀ s i, I.const s i ≤ δ) ∧
          I.Orients J δ (ruleTL (groupNames p) (groupEqs p)) (ruleTR (groupNames p) (groupEqs p)) := by
  classical
  obtain ⟨rs, w⟩ := p
  obtain ⟨n, g, hr, hw⟩ := hp
  -- the group acts on itself
  let G := Equiv.Perm (Fin n)
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let ρ : G →* Equiv.Perm (Fin (Fintype.card G)) :=
    { toFun := fun x => (e.symm.trans (Equiv.mulLeft x)).trans e
      map_one' := by
        ext i
        simp
      map_mul' := fun x y => by
        ext i
        simp }
  have hρ : ∀ x i, ρ x i = e (x * e.symm i) := fun _ _ => rfl
  have hfix : ∀ i, ρ (evalG g w) i ≠ i := by
    intro i hi
    rw [hρ] at hi
    have h1 : evalG g w * e.symm i = e.symm i := by
      have h2 := congrArg e.symm hi
      rwa [Equiv.symm_apply_apply] at h2
    exact hw (mul_eq_right.1 h1)
  obtain ⟨χ, hχ⟩ := exists_colouring (ρ (evalG g w)) hfix
  have hsol := solution_of_group (R := R) χ (fun i => ρ (g i)) (rs := rs) (h := w)
    (fun r hr' => by rw [evalG_map, hr r hr', map_one]) (fun i => by rw [evalG_map]; exact hχ i)
  refine ⟨Fintype.card G, Fintype.card_pos, fun J hJ δ => ?_⟩
  obtain ⟨j, hj⟩ := hJ
  obtain ⟨h1, h2⟩ := tau_orients_of_solution hj δ (groupNames (rs, w)) hsol
  refine ⟨_, h2 fun s i hi => ⟨i, hi, ?_⟩, solI_entries (fun s i k => ?_) δ j, h1⟩
  · show 1 ≤ (1 : Matrix _ _ R) i i + barM χ (fun i => ρ (g i)) s i i
    rw [Matrix.one_apply_eq]
    exact le_add_of_nonneg_right (zero_le _)
  · show (1 : Matrix _ _ R) i k + barM χ (fun i => ρ (g i)) (s / 2) i k ≤ 2
    have h3 : (1 : Matrix (Fin (Fintype.card G)) (Fin (Fintype.card G)) R) i k ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs
      · exact le_rfl
      · exact zero_le _
    have h4 := add_le_add h3 (barM_le_one (R := R) χ (fun i => ρ (g i)) (s / 2) i k)
    rwa [one_add_one_eq_two] at h4

/-- For every coefficient semiring `R`, the rule of the relators and the word `h` is oriented by a
matrix interpretation over `R` of some dimension if and only if `h` survives in a finite quotient, and then
a monotone interpretation with the first coordinate as strict coordinate, the step one, matrix entries at
most two and vector entries at most one orients it. -/
theorem some_dimension_iff [Archimedean R] {K : Type*} [Field K] (φ : R →+* K)
    (hφ : Function.Injective φ) (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) :
    ((∃ (D : ℕ) (J : Set (Fin D)) (δ : R), 0 < δ ∧ ∃ I : Interpretation R (sig ℕ) D,
      I.Orients J δ (ruleTL (groupNames p) (groupEqs p)) (ruleTR (groupNames p) (groupEqs p))) ↔
        Survives p) ∧
    ((∃ (D : ℕ) (I : Interpretation R (sig ℕ) (D + 1)), I.IsMonotone {0} ∧
      ((∀ s q i k, I.mat s q i k ≤ 2) ∧ ∀ s i, I.const s i ≤ 1) ∧ I.Orients {0} 1 (ruleTL (groupNames p) (groupEqs p)) (ruleTR (groupNames p) (groupEqs p))) ↔
        Survives p) := by
  refine ⟨⟨?_, fun hp => ?_⟩, ⟨?_, fun hp => ?_⟩⟩
  · rintro ⟨D, J, δ, hδ, I, h⟩
    exact survives_of_orients φ hφ hδ h
  · obtain ⟨D, hD, h⟩ := orients_of_survives (R := R) hp
    obtain ⟨I, _, _, h1⟩ := h Set.univ ⟨⟨0, hD⟩, trivial⟩ 1
    exact ⟨D, Set.univ, 1, one_pos, I, h1⟩
  · rintro ⟨D, I, _, _, h⟩
    exact survives_of_orients φ hφ one_pos h
  · obtain ⟨D, hD, h⟩ := orients_of_survives (R := R) hp
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    obtain ⟨I, h1, h2, h3⟩ := h {0} ⟨0, rfl⟩ 1
    exact ⟨D', I, h1, h2, h3⟩

end Equivalence

end ObservationBoundary.Meta.MatrixTermination
