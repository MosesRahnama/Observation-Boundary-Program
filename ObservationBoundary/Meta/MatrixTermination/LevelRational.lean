/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelFamilies
import Mathlib.NumberTheory.SumFourSquares

set_option autoImplicit false

/-!
# Equations in rational numbers

`SolvableRat p` states that the equation `P = Q` between the two polynomials with natural coefficients of the pair `p`
has a solution in rational numbers. The difference `P - Q` is a polynomial with integer coefficients (`diffPoly`), and
each polynomial with integer coefficients is such a difference (`diffPoly_surjective`). The equation `P = Q` has a
rational solution if and only if `P - Q` has a rational zero (`solvableRat_polynomials`). So `SolvableRat` is Hilbert's
tenth problem over the rational numbers, with the pair `p` as the code of the polynomial `P - Q`.

This problem and the solvability of equations in nonnegative rational numbers are many-one equivalent
(`solvableRat_equiv`). In one direction each unknown becomes the difference of two nonnegative unknowns, and the
negative terms move to the other side of the equation. In the other direction each unknown becomes the sum of the
squares of four rational unknowns, since a rational number is nonnegative if and only if it is such a sum. Both maps are
primitive recursive.

Hence for `d ≥ 2` states and `s ≥ 1` steps each level over the nonnegative rational numbers is many-one equivalent to
Hilbert's tenth problem over the rational numbers, for systems (`systems_equiv_rat`) and for pairs (`steps_equiv_rat`).

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

/-- The equation between the two polynomials of a pair has a solution in rational numbers. -/
def SolvableRat (p : List (List ℕ) × List (List ℕ)) : Prop := ∃ m : ℕ → ℚ, value m p.1 = value m p.2

/-! ## Homomorphisms and substitutions -/

section Substitution

/-- A homomorphism carries the value of a polynomial to the value at the images of the unknowns. -/
theorem value_hom {R S T : Type*} [CommSemiring R] [CommSemiring S] [FunLike T R S] [RingHomClass T R S] (φ : T)
    (m : ℕ → R) (P : List (List ℕ)) : φ (value m P) = value (fun k => φ (m k)) P := by
  unfold value
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun w _ => ?_
  show φ (w.map m).prod = (w.map fun k => φ (m k)).prod
  rw [map_list_prod, List.map_map]
  rfl

/-- The value of a polynomial at nonnegative rational numbers is its value at the same numbers in `ℚ`. -/
theorem coe_value (u : ℕ → ℚ≥0) (P : List (List ℕ)) : ((value u P : ℚ≥0) : ℚ) = value (fun k => (u k : ℚ)) P :=
  value_hom NNRat.coeHom u P

/-- The polynomial `P` with the polynomial `S k` in place of each unknown `k`. -/
def substP (S : ℕ → List (List ℕ)) (P : List (List ℕ)) : List (List ℕ) :=
  P.flatMap fun w => w.foldr (fun k Q => mulP (S k) Q) [[]]

theorem value_substP {R : Type*} [CommSemiring R] (m : ℕ → R) (S : ℕ → List (List ℕ)) (P : List (List ℕ)) :
    value m (substP S P) = value (fun k => value m (S k)) P := by
  have key : ∀ w : List ℕ, value m (w.foldr (fun k Q => mulP (S k) Q) [[]]) = (w.map fun k => value m (S k)).prod :=
    fun w => by
      induction w with
      | nil => exact value_one m
      | cons k w ih => rw [List.foldr_cons, value_mulP, ih, List.map_cons, List.prod_cons]
  unfold substP
  rw [value_flatMap]
  exact congrArg List.sum (List.map_congr_left fun w _ => key w)

theorem substP_primrec {S : ℕ → List (List ℕ)} (hS : Primrec S) : Primrec (substP S) := by
  have h : Primrec₂ fun (_ : List (List ℕ) × List ℕ) (b : ℕ × List (List ℕ)) => mulP (S b.1) b.2 :=
    mulP_primrec.comp (hS.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_flatMap Primrec.id (Primrec.list_foldr Primrec.snd (Primrec.const [[]]) h).to₂

end Substitution

/-! ## From rational to nonnegative rational unknowns -/

section Differences

/-- The product of the differences `x (2 k) - x (2 k + 1)` for the unknowns `k` of a monomial. The first list contains
the monomials of the product with the sign `+`, the second list the monomials with the sign `-`. -/
def diffW (w : List ℕ) : List (List ℕ) × List (List ℕ) :=
  w.foldr (fun k q => (mulP [[2 * k]] q.1 ++ mulP [[2 * k + 1]] q.2, mulP [[2 * k]] q.2 ++ mulP [[2 * k + 1]] q.1))
    ([[]], [])

/-- The equation `P = Q` with the difference `x (2 k) - x (2 k + 1)` in place of each unknown `k`. The terms with the
sign `-` are on the other side. -/
def diffE (p : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  ((p.1.flatMap fun w => (diffW w).1) ++ p.2.flatMap fun w => (diffW w).2,
    (p.1.flatMap fun w => (diffW w).2) ++ p.2.flatMap fun w => (diffW w).1)

theorem value_diffW (y : ℕ → ℚ) (w : List ℕ) :
    value y (diffW w).1 - value y (diffW w).2 = (w.map fun k => y (2 * k) - y (2 * k + 1)).prod := by
  induction w with
  | nil =>
    show value y [[]] - value y [] = 1
    rw [value_one]
    exact sub_zero 1
  | cons k w ih =>
    show value y (mulP [[2 * k]] (diffW w).1 ++ mulP [[2 * k + 1]] (diffW w).2) -
      value y (mulP [[2 * k]] (diffW w).2 ++ mulP [[2 * k + 1]] (diffW w).1) = _
    rw [List.map_cons, List.prod_cons, ← ih]
    simp only [value_append, value_mulP, value_unknown]
    ring

theorem value_diffP (y : ℕ → ℚ) (P : List (List ℕ)) :
    value y (P.flatMap fun w => (diffW w).1) - value y (P.flatMap fun w => (diffW w).2) =
      value (fun k => y (2 * k) - y (2 * k + 1)) P := by
  induction P with
  | nil => exact sub_zero 0
  | cons w P ih =>
    show _ = (w.map fun k => y (2 * k) - y (2 * k + 1)).prod + value (fun k => y (2 * k) - y (2 * k + 1)) P
    rw [List.flatMap_cons, List.flatMap_cons, value_append, value_append, ← ih, ← value_diffW]
    ring

/-- Nonnegative numbers `u` solve the new equation if and only if the differences `u (2 k) - u (2 k + 1)` solve the
equation `P = Q`. -/
theorem holds_diffE (u : ℕ → ℚ≥0) (p : List (List ℕ) × List (List ℕ)) : Holds u (diffE p) ↔
    value (fun k => (u (2 * k) : ℚ) - (u (2 * k + 1) : ℚ)) p.1 =
      value (fun k => (u (2 * k) : ℚ) - (u (2 * k + 1) : ℚ)) p.2 := by
  have h1 := value_diffP (fun k => (u k : ℚ)) p.1
  have h2 := value_diffP (fun k => (u k : ℚ)) p.2
  unfold Holds diffE
  rw [← NNRat.coe_inj, coe_value, coe_value, value_append, value_append, ← h1, ← h2]
  constructor
  · intro h
    linarith
  · intro h
    linarith

theorem diffW_primrec : Primrec diffW := by
  have k0 : Primrec fun a : List ℕ × ℕ × (List (List ℕ) × List (List ℕ)) => 2 * a.2.1 :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd)
  have m0 := poly_primrec (mono_primrec k0)
  have m1 := poly_primrec (mono_primrec (Primrec.succ.comp k0))
  have q1 : Primrec fun a : List ℕ × ℕ × (List (List ℕ) × List (List ℕ)) => a.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have q2 : Primrec fun a : List ℕ × ℕ × (List (List ℕ) × List (List ℕ)) => a.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h : Primrec₂ fun (_ : List ℕ) (b : ℕ × (List (List ℕ) × List (List ℕ))) =>
      (mulP [[2 * b.1]] b.2.1 ++ mulP [[2 * b.1 + 1]] b.2.2, mulP [[2 * b.1]] b.2.2 ++ mulP [[2 * b.1 + 1]] b.2.1) :=
    Primrec.pair (Primrec.list_append.comp (mulP_primrec.comp m0 q1) (mulP_primrec.comp m1 q2))
      (Primrec.list_append.comp (mulP_primrec.comp m0 q2) (mulP_primrec.comp m1 q1))
  exact Primrec.list_foldr Primrec.id (Primrec.const _) h

theorem diffE_primrec : Primrec diffE := by
  have h1 : ∀ {f : List (List ℕ) × List (List ℕ) → List (List ℕ)}, Primrec f →
      Primrec fun p => (f p).flatMap fun w => (diffW w).1 := fun hf =>
    Primrec.list_flatMap hf (Primrec.fst.comp (diffW_primrec.comp Primrec.snd)).to₂
  have h2 : ∀ {f : List (List ℕ) × List (List ℕ) → List (List ℕ)}, Primrec f →
      Primrec fun p => (f p).flatMap fun w => (diffW w).2 := fun hf =>
    Primrec.list_flatMap hf (Primrec.snd.comp (diffW_primrec.comp Primrec.snd)).to₂
  exact Primrec.pair (Primrec.list_append.comp (h1 Primrec.fst) (h2 Primrec.snd))
    (Primrec.list_append.comp (h2 Primrec.fst) (h1 Primrec.snd))

/-- **Differences.** The solvability of equations in rational numbers is reducible to the solvability of equations in
nonnegative rational numbers. -/
theorem solvableRat_red : Red ℚ≥0 SolvableRat := by
  refine ⟨diffE, diffE_primrec, fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨m, hm⟩
    let u : ℕ → ℚ≥0 := fun n => if n % 2 = 0 then (m (n / 2)).toNNRat else (-(m (n / 2))).toNNRat
    have hu : (fun k => (u (2 * k) : ℚ) - (u (2 * k + 1) : ℚ)) = m := funext fun k => by
      have e0 : u (2 * k) = (m k).toNNRat := by
        simp only [u]
        rw [if_pos (by omega), show 2 * k / 2 = k by omega]
      have e1 : u (2 * k + 1) = (-(m k)).toNNRat := by
        simp only [u]
        rw [if_neg (by omega), show (2 * k + 1) / 2 = k by omega]
      rw [e0, e1]
      exact toNNRat_sub_toNNRat_neg (m k)
    refine ⟨u, (holds_diffE u p).2 ?_⟩
    rw [hu]
    exact hm
  · rintro ⟨u, hu⟩
    exact ⟨_, (holds_diffE u p).1 hu⟩

end Differences

/-! ## From nonnegative rational to rational unknowns -/

section Squares

/-- **Four squares.** Each nonnegative rational number is a sum of four squares of rational numbers. For `x = n / e` the
natural number `n e` is a sum of four squares, and `x = n e / e ^ 2`. -/
theorem sum_four_squares_rat (x : ℚ≥0) : ∃ a b c d : ℚ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = x := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (x.num * x.den)
  have h1 : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2 = (x.num : ℚ) * (x.den : ℚ) := by
    exact_mod_cast h
  have h2 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.den_ne_zero
  have h3 : (x.num : ℚ) / (x.den : ℚ) = (x : ℚ) := by
    rw [← NNRat.coe_natCast, ← NNRat.coe_natCast, ← NNRat.coe_div, NNRat.num_div_den]
  refine ⟨a / x.den, b / x.den, c / x.den, d / x.den, ?_⟩
  have h4 : (a / x.den : ℚ) ^ 2 + (b / x.den : ℚ) ^ 2 + (c / x.den : ℚ) ^ 2 + (d / x.den : ℚ) ^ 2 =
      ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2) / ((x.den : ℚ) * (x.den : ℚ)) := by ring
  rw [h4, h1, mul_div_mul_right _ _ h2, h3]

/-- The sum of the squares of the unknowns `4 k`, `4 k + 1`, `4 k + 2` and `4 k + 3`. -/
def sqP (k : ℕ) : List (List ℕ) :=
  [[4 * k, 4 * k], [4 * k + 1, 4 * k + 1], [4 * k + 2, 4 * k + 2], [4 * k + 3, 4 * k + 3]]

/-- The equation `P = Q` with a sum of four squares in place of each unknown. -/
def sqE (p : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) := (substP sqP p.1, substP sqP p.2)

theorem value_sqP (y : ℕ → ℚ) (k : ℕ) : value y (sqP k) =
    y (4 * k) ^ 2 + y (4 * k + 1) ^ 2 + y (4 * k + 2) ^ 2 + y (4 * k + 3) ^ 2 := by
  simp only [value, sqP, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
  ring

/-- If the sums of four squares have the values `u k`, the new equation is the equation `P = Q` for the numbers
`u k`. -/
theorem holds_sqE {y : ℕ → ℚ} {u : ℕ → ℚ≥0} (h : ∀ k, value y (sqP k) = u k) (p : List (List ℕ) × List (List ℕ)) :
    Holds y (sqE p) ↔ value u p.1 = value u p.2 := by
  unfold Holds sqE
  rw [value_substP, value_substP, funext h, ← coe_value, ← coe_value, NNRat.coe_inj]

theorem sqE_primrec : Primrec sqE := by
  have h4 : ∀ i : ℕ, Primrec fun k : ℕ => [4 * k + i, 4 * k + i] := fun i => by
    have h : Primrec fun k : ℕ => 4 * k + i :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const i)
    exact Primrec.list_cons.comp h (mono_primrec h)
  have h : Primrec sqP :=
    Primrec.list_cons.comp (h4 0) (Primrec.list_cons.comp (h4 1) (poly2_primrec (h4 2) (h4 3)))
  exact Primrec.pair ((substP_primrec h).comp Primrec.fst) ((substP_primrec h).comp Primrec.snd)

/-- **Sums of squares.** The solvability of equations in nonnegative rational numbers is reducible to the solvability of
equations in rational numbers. -/
theorem solvable_nonneg_red : Red ℚ (Solvable ℚ≥0) := by
  refine ⟨sqE, sqE_primrec, fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu⟩
    choose a b c d h using fun k => sum_four_squares_rat (u k)
    let y : ℕ → ℚ := fun n => if n % 4 = 0 then a (n / 4) else if n % 4 = 1 then b (n / 4)
      else if n % 4 = 2 then c (n / 4) else d (n / 4)
    refine ⟨y, (holds_sqE (fun k => ?_) p).2 hu⟩
    have e0 : y (4 * k) = a k := by
      simp only [y]
      rw [if_pos (by omega), show 4 * k / 4 = k by omega]
    have e1 : y (4 * k + 1) = b k := by
      simp only [y]
      rw [if_neg (by omega), if_pos (by omega), show (4 * k + 1) / 4 = k by omega]
    have e2 : y (4 * k + 2) = c k := by
      simp only [y]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (4 * k + 2) / 4 = k by omega]
    have e3 : y (4 * k + 3) = d k := by
      simp only [y]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (4 * k + 3) / 4 = k by omega]
    rw [value_sqP, e0, e1, e2, e3, h]
  · rintro ⟨y, hy⟩
    have h0 : ∀ k, 0 ≤ value y (sqP k) := fun k => by
      rw [value_sqP]
      positivity
    exact ⟨fun k => ⟨value y (sqP k), h0 k⟩, (holds_sqE (fun _ => rfl) p).1 hy⟩

end Squares

/-! ## The equivalence -/

/-- **The equivalence.** The solvability of equations between two polynomials with natural coefficients in rational
numbers and the solvability of these equations in nonnegative rational numbers are many-one equivalent. -/
theorem solvableRat_equiv : ManyOneEquiv SolvableRat (Solvable ℚ≥0) :=
  ⟨solvableRat_red.manyOne, solvable_nonneg_red.manyOne⟩

/-- **Systems.** The class of the systems with a proof with `d ≥ 2` states and `s ≥ 1` steps over the nonnegative
rational numbers is many-one equivalent to the solvability of equations in rational numbers. -/
theorem systems_equiv_rat {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) : ManyOneEquiv SolvableRat
    fun X : List (List ℕ × List ℕ) => Steps ℚ≥0 d s X [] :=
  solvableRat_equiv.trans (systems_equiv hd hs)

/-- **Pairs.** The same equivalence for the class of the pairs of systems. -/
theorem steps_equiv_rat {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) : ManyOneEquiv SolvableRat
    fun q : List (List ℕ × List ℕ) × List (List ℕ × List ℕ) => Steps ℚ≥0 d s q.1 q.2 :=
  solvableRat_equiv.trans (steps_equiv hd hs)

/-! ## Polynomials with integer coefficients -/

section IntegerPolynomials

/-- The polynomial `P - Q` with integer coefficients for a pair of polynomials with natural coefficients. -/
noncomputable def diffPoly (p : List (List ℕ) × List (List ℕ)) : MvPolynomial ℕ ℤ :=
  value MvPolynomial.X p.1 - value MvPolynomial.X p.2

theorem aeval_diffPoly (m : ℕ → ℚ) (p : List (List ℕ) × List (List ℕ)) :
    MvPolynomial.aeval m (diffPoly p) = value m p.1 - value m p.2 := by
  unfold diffPoly
  rw [map_sub, value_hom, value_hom]
  simp only [MvPolynomial.aeval_X]

/-- Each polynomial with integer coefficients is a difference of two polynomials with natural coefficients. -/
theorem diffPoly_surjective : Function.Surjective diffPoly := by
  intro G
  induction G using MvPolynomial.induction_on with
  | C z =>
    refine ⟨(List.replicate z.toNat [], List.replicate (-z).toNat []), ?_⟩
    have h : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by omega
    unfold diffPoly
    rw [value_replicate_nil, value_replicate_nil, ← map_natCast (MvPolynomial.C (R := ℤ) (σ := ℕ)),
      ← map_natCast (MvPolynomial.C (R := ℤ) (σ := ℕ)), ← map_sub, h]
  | add a b ha hb =>
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨q, rfl⟩ := hb
    refine ⟨(p.1 ++ q.1, p.2 ++ q.2), ?_⟩
    simp only [diffPoly, value_append]
    ring
  | mul_X a i ha =>
    obtain ⟨p, rfl⟩ := ha
    refine ⟨(mulP p.1 [[i]], mulP p.2 [[i]]), ?_⟩
    simp only [diffPoly, value_mulP, value_unknown]
    ring

/-- If `P - Q` is the polynomial `F`, the equation `P = Q` has a rational solution if and only if `F` has a rational
zero. -/
theorem solvableRat_iff_zero {n : ℕ} {F : MvPolynomial (Fin n) ℤ} {p : List (List ℕ) × List (List ℕ)}
    (h : diffPoly p = MvPolynomial.rename Fin.val F) :
    SolvableRat p ↔ ∃ x : Fin n → ℚ, MvPolynomial.aeval x F = 0 := by
  have key : ∀ m : ℕ → ℚ, value m p.1 = value m p.2 ↔ MvPolynomial.aeval (m ∘ Fin.val) F = 0 := fun m => by
    rw [← sub_eq_zero, ← aeval_diffPoly, h, MvPolynomial.aeval_rename]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨_, (key m).1 hm⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun k => if hk : k < n then x ⟨k, hk⟩ else 0, (key _).2 ?_⟩
    have e : (fun k => if hk : k < n then x ⟨k, hk⟩ else 0) ∘ Fin.val = x := funext fun i => dif_pos i.2
    rw [e]
    exact hx

/-- **Hilbert's tenth problem over the rational numbers.** For each polynomial `F` with integer coefficients some pair
of polynomials with natural coefficients has the difference `F`, and the difference of each pair is such a polynomial
`F`. In both cases the equation of the pair has a rational solution if and only if `F` has a rational zero. -/
theorem solvableRat_polynomials :
    (∀ {n : ℕ} (F : MvPolynomial (Fin n) ℤ), ∃ p : List (List ℕ) × List (List ℕ),
      diffPoly p = MvPolynomial.rename Fin.val F ∧
        (SolvableRat p ↔ ∃ x : Fin n → ℚ, MvPolynomial.aeval x F = 0)) ∧
    ∀ p : List (List ℕ) × List (List ℕ), ∃ (n : ℕ) (F : MvPolynomial (Fin n) ℤ),
      diffPoly p = MvPolynomial.rename Fin.val F ∧
        (SolvableRat p ↔ ∃ x : Fin n → ℚ, MvPolynomial.aeval x F = 0) := by
  constructor
  · intro n F
    obtain ⟨p, hp⟩ := diffPoly_surjective (MvPolynomial.rename Fin.val F)
    exact ⟨p, hp, solvableRat_iff_zero hp⟩
  · intro p
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ k ∈ (diffPoly p).vars, k < n :=
      ⟨(diffPoly p).vars.sup id + 1, fun k hk => Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩
    obtain ⟨F, hF⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range (diffPoly p) (Fin.val : Fin n → ℕ)
      Fin.val_injective fun k hk => ⟨⟨k, hn k hk⟩, rfl⟩
    exact ⟨n, F, hF.symm, solvableRat_iff_zero hF.symm⟩

end IntegerPolynomials

end ObservationBoundary.Meta.MatrixTermination.Levels
