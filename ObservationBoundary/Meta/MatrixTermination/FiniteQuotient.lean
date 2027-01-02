/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.FiniteType
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

/-!
# A word in invertible matrices that is not one survives in a finite group

A nonzero element of an integral domain of finite type over `ℤ` is nonzero in some finite quotient field.
So for finitely many invertible matrices over a field, a finite list of words with the value one and one
word with another value, a finite group has elements with the same properties. This is Malcev's theorem on
finitely generated linear groups, in the form that the reduction needs.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

/-! ## Finite quotient fields -/

/-- The ring of integers is a Jacobson ring: a nonzero integer lies outside some maximal ideal. -/
theorem isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h0 : P = ⊥
  · subst h0
    refine le_antisymm (fun x hx => ?_) Ideal.le_jacobson
    by_contra hx0
    have hx0' : x ≠ 0 := fun h => hx0 (by rw [h]; exact Ideal.zero_mem _)
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hprime).irreducible
    have h1 : x ∈ Ideal.span {(p : ℤ)} := by
      have h2 := Ideal.mem_sInf.1 hx (show Ideal.span {(p : ℤ)} ∈ _ from ⟨bot_le, hmax⟩)
      exact h2
    rw [Ideal.mem_span_singleton] at h1
    have h3 : p ∣ x.natAbs := Int.natCast_dvd.1 h1
    have h4 := Nat.le_of_dvd (Int.natAbs_pos.2 hx0') h3
    omega
  · haveI := hP.isMaximal h0
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- A nonzero element of an integral domain of finite type over the integers lies outside some
maximal ideal with a finite quotient. -/
theorem exists_finite_quotient_field {A : Type*} [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A]
    {f : A} (hf : f ≠ 0) : ∃ m : Ideal A, m.IsMaximal ∧ f ∉ m ∧ Finite (A ⧸ m) := by
  haveI := isJacobsonRing_int
  haveI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℤ)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out ‹_› Ideal.isRadical_bot
  have hex : ∃ m : Ideal A, m.IsMaximal ∧ f ∉ m := by
    by_contra hcon
    push_neg at hcon
    have h1 : f ∈ (⊥ : Ideal A).jacobson := Ideal.mem_sInf.2 fun {m} hm => hcon m hm.2
    rw [hbot] at h1
    exact hf h1
  obtain ⟨m, hm, hfm⟩ := hex
  refine ⟨m, hm, hfm, ?_⟩
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType ℤ (A ⧸ m) :=
    Algebra.FiniteType.of_surjective ‹_› (Ideal.Quotient.mkₐ ℤ m) (Ideal.Quotient.mkₐ_surjective ℤ m)
  haveI hfin : Module.Finite ℤ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℤ (A ⧸ m)
  have hnot : ¬ Function.Injective (algebraMap ℤ (A ⧸ m)) := fun hinj => by
    obtain ⟨b, hb⟩ := (isField_of_isIntegral_of_isField hinj
      (Field.toIsField (A ⧸ m))).mul_inv_cancel (show (2 : ℤ) ≠ 0 by omega)
    omega
  have hk : ∃ n : ℤ, n ≠ 0 ∧ algebraMap ℤ (A ⧸ m) n = 0 := by
    by_contra hcon
    push_neg at hcon
    exact hnot ((injective_iff_map_eq_zero _).2 fun n hn => by
      by_contra h
      exact hcon n h hn)
  obtain ⟨n, hn, hn0⟩ := hk
  refine Module.finite_of_fg_torsion _ fun {x} => ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
  show n • x = 0
  rw [Algebra.smul_def, hn0, zero_mul]

/-! ## Words in a group -/

/-- The value of a word: a letter `(i, true)` is `g i`, a letter `(i, false)` is the inverse of `g i`. -/
def evalG {G : Type*} [Group G] (g : ℕ → G) (w : List (ℕ × Bool)) : G :=
  (w.map fun l => if l.2 then g l.1 else (g l.1)⁻¹).prod

theorem evalG_nil {G : Type*} [Group G] (g : ℕ → G) : evalG g [] = 1 := rfl

theorem evalG_cons {G : Type*} [Group G] (g : ℕ → G) (l : ℕ × Bool) (w : List (ℕ × Bool)) :
    evalG g (l :: w) = (if l.2 then g l.1 else (g l.1)⁻¹) * evalG g w := by
  rw [evalG, List.map_cons, List.prod_cons]
  rfl

theorem evalG_map {G H : Type*} [Group G] [Group H] (φ : G →* H) (g : ℕ → G)
    (w : List (ℕ × Bool)) : evalG (fun i => φ (g i)) w = φ (evalG g w) := by
  induction w with
  | nil => rw [evalG_nil, evalG_nil, map_one]
  | cons l w ih =>
    rw [evalG_cons, evalG_cons, ih, map_mul]
    split_ifs
    · rfl
    · rw [map_inv]

/-- A pair of a list of relators and a word `h`, such that some finite group of permutations has elements
for the generators with every relator equal to one and `h` different from one. So `h` survives in a finite
quotient of the group with these generators and relators. -/
def Survives (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) : Prop :=
  ∃ (n : ℕ) (g : ℕ → Equiv.Perm (Fin n)), (∀ r ∈ p.1, evalG g r = 1) ∧ evalG g p.2 ≠ 1

/-- Every finite group is a group of permutations, so any finite group can take the place of the group of
permutations in `Survives`. -/
theorem survives_of_finite {G : Type*} [Group G] [Finite G] {rs : List (List (ℕ × Bool))}
    {h : List (ℕ × Bool)} {g : ℕ → G} (hr : ∀ r ∈ rs, evalG g r = 1) (hh : evalG g h ≠ 1) :
    Survives (rs, h) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin G
  let φ : G →* Equiv.Perm (Fin n) :=
    { toFun := fun x => (e.symm.trans (MulAction.toPerm x)).trans e
      map_one' := by
        ext i
        simp
      map_mul' := fun x y => by
        ext i
        simp [mul_assoc] }
  have hφ : Function.Injective φ := by
    intro x y hxy
    have h1 := Equiv.congr_fun hxy (e 1)
    have h2 : e (x * 1) = e (y * 1) := by simpa [φ] using h1
    simpa using e.injective h2
  refine ⟨n, fun i => φ (g i), fun r hr' => ?_, fun h1 => hh ?_⟩
  · rw [evalG_map, hr r hr', map_one]
  · rw [evalG_map] at h1
    exact hφ (h1.trans (map_one φ).symm)

theorem survives_iff (rs : List (List (ℕ × Bool))) (h : List (ℕ × Bool)) :
    Survives (rs, h) ↔ ∃ (G : Type) (_ : Group G) (_ : Finite G) (g : ℕ → G),
      (∀ r ∈ rs, evalG g r = 1) ∧ evalG g h ≠ 1 :=
  ⟨fun ⟨n, g, h1, h2⟩ => ⟨Equiv.Perm (Fin n), inferInstance, inferInstance, g, h1, h2⟩,
    fun ⟨_, _, _, _, h1, h2⟩ => survives_of_finite h1 h2⟩

/-! ## Matrices -/

section Matrices

variable {K : Type*} [Field K] {D : ℕ}

/-- Let `g` be a family of invertible matrices over a field that is one outside a finite set. If
the relators have the value one and `h` has another value, then `h` survives in a finite group. -/
theorem survives_of_matrices {g : ℕ → (Matrix (Fin D) (Fin D) K)ˣ} (S : Finset ℕ)
    (hS : ∀ i, i ∉ S → g i = 1) {rs : List (List (ℕ × Bool))} {h : List (ℕ × Bool)}
    (hr : ∀ r ∈ rs, evalG g r = 1) (hh : evalG g h ≠ 1) : Survives (rs, h) := by
  classical
  -- the ring of the entries
  let T : Finset K := S.biUnion fun i => Finset.univ.biUnion fun a : Fin D =>
    Finset.univ.biUnion fun b : Fin D =>
      {(g i : Matrix (Fin D) (Fin D) K) a b, (↑(g i)⁻¹ : Matrix (Fin D) (Fin D) K) a b}
  let A : Subalgebra ℤ K := Algebra.adjoin ℤ (T : Set K)
  haveI : Algebra.FiniteType ℤ A :=
    A.fg_iff_finiteType.1 ⟨T, rfl⟩
  have mem1 : ∀ i a b, (g i : Matrix (Fin D) (Fin D) K) a b ∈ A := by
    intro i a b
    by_cases hi : i ∈ S
    · refine Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, hi,
        Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, ?_⟩⟩⟩))
      exact Finset.mem_insert_self _ _
    · rw [hS i hi, Units.val_one, Matrix.one_apply]
      split_ifs
      · exact A.one_mem
      · exact A.zero_mem
  have mem2 : ∀ i a b, (↑(g i)⁻¹ : Matrix (Fin D) (Fin D) K) a b ∈ A := by
    intro i a b
    by_cases hi : i ∈ S
    · refine Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, hi,
        Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, ?_⟩⟩⟩))
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [hS i hi, inv_one, Units.val_one, Matrix.one_apply]
      split_ifs
      · exact A.one_mem
      · exact A.zero_mem
  -- the matrices over the ring of the entries
  let ι : Matrix (Fin D) (Fin D) A →+* Matrix (Fin D) (Fin D) K := A.val.toRingHom.mapMatrix
  have hι : Function.Injective ι := fun M N hMN => by
    ext a b
    exact congrFun (congrFun hMN a) b
  let M : ℕ → Matrix (Fin D) (Fin D) A := fun i => Matrix.of fun a b => ⟨_, mem1 i a b⟩
  let N : ℕ → Matrix (Fin D) (Fin D) A := fun i => Matrix.of fun a b => ⟨_, mem2 i a b⟩
  have hM : ∀ i, ι (M i) = (g i : Matrix (Fin D) (Fin D) K) := fun i => rfl
  have hN : ∀ i, ι (N i) = (↑(g i)⁻¹ : Matrix (Fin D) (Fin D) K) := fun i => rfl
  let u : ℕ → (Matrix (Fin D) (Fin D) A)ˣ := fun i =>
    ⟨M i, N i, hι ((map_mul ι _ _).trans ((Units.mul_inv (g i)).trans (map_one ι).symm)),
      hι ((map_mul ι _ _).trans ((Units.inv_mul (g i)).trans (map_one ι).symm))⟩
  have hu : ∀ i, Units.map ι.toMonoidHom (u i) = g i := fun i => Units.ext rfl
  have hev : ∀ w, Units.map ι.toMonoidHom (evalG u w) = evalG g w := by
    intro w
    rw [← evalG_map]
    exact congrArg (fun f => evalG f w) (funext hu)
  have hinj : Function.Injective (Units.map ι.toMonoidHom) := Units.map_injective hι
  -- an entry that separates `h` from one
  have hne : evalG u h ≠ 1 := fun h1 => hh (by rw [← hev, h1, map_one])
  have hentry : ∃ a b, (evalG u h).val a b -
      (1 : Matrix (Fin D) (Fin D) A) a b ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    refine hne (Units.ext ?_)
    ext a b
    exact congrArg Subtype.val (sub_eq_zero.1 (hcon a b))
  obtain ⟨a, b, hab⟩ := hentry
  obtain ⟨m, _, hm, hfin⟩ := exists_finite_quotient_field hab
  haveI : Finite (Matrix (Fin D) (Fin D) (A ⧸ m)) :=
    inferInstanceAs (Finite (Fin D → Fin D → A ⧸ m))
  let ψ : Matrix (Fin D) (Fin D) A →+* Matrix (Fin D) (Fin D) (A ⧸ m) :=
    (Ideal.Quotient.mk m).mapMatrix
  refine survives_of_finite (G := (Matrix (Fin D) (Fin D) (A ⧸ m))ˣ)
    (g := fun i => Units.map ψ.toMonoidHom (u i)) (fun r hr' => ?_) fun h1 => ?_
  · have h2 : evalG u r = 1 := hinj (by rw [hev, hr r hr', map_one])
    rw [evalG_map, h2, map_one]
  · rw [evalG_map] at h1
    have h2 : ψ (evalG u h).val = 1 := congrArg Units.val h1
    have h3 := congrFun (congrFun h2 a) b
    rw [← map_one ψ] at h3
    have h4 : Ideal.Quotient.mk m ((evalG u h).val a b) =
        Ideal.Quotient.mk m ((1 : Matrix (Fin D) (Fin D) A) a b) := h3
    exact hm (Ideal.Quotient.eq.1 h4)

end Matrices

end ObservationBoundary.Meta.MatrixTermination
