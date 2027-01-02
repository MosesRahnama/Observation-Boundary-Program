/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.StringRewriting

set_option autoImplicit false

/-!
# String rewriting systems and matrix interpretations of a fixed dimension

The input is a list of equations `y = 1 + w` and `u = w`, where `u` and `w` are products of unknowns. For
every dimension `D` of at least one the file gives a finite string rewriting system. A matrix
interpretation of dimension `D` over the natural numbers orients every rule of the system if and only if
the equations have a solution in positive natural numbers. The system contains one letter for every
permutation of `D` points. Its rules force these letters to act as all permutations of the coordinates, so
a matrix that commutes with them has the same sum in each column, and this sum is the value of the unknown.
For `D = 1` the interpretations are the linear functions `m x + c`.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## Entries inside the strong components -/

section Blocks

variable {D : ℕ} (M : ℕ → Matrix (Fin D) (Fin D) ℕ) (Γ : List ℕ)

theorem Comp.refl' (i : Fin D) : Comp M Γ i i := ⟨Reach.refl i, Reach.refl i⟩

variable {M Γ}

theorem Comp.symm' {i j : Fin D} (h : Comp M Γ i j) : Comp M Γ j i := ⟨h.2, h.1⟩

theorem Comp.trans' {i j k : Fin D} (h1 : Comp M Γ i j) (h2 : Comp M Γ j k) : Comp M Γ i k :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

variable (M Γ)

open Classical in
/-- The entries between places of one strong component, zero elsewhere. -/
noncomputable def blk (A : Matrix (Fin D) (Fin D) ℕ) : Matrix (Fin D) (Fin D) ℕ :=
  Matrix.of fun i j => if Comp M Γ i j then A i j else 0

variable {M Γ}

/-- Words. -/
theorem blk_append {u v : List ℕ} (hu : ∀ a ∈ u, a ∈ Γ) (hv : ∀ a ∈ v, a ∈ Γ) :
    blk M Γ (matW M (u ++ v)) = blk M Γ (matW M u) * blk M Γ (matW M v) := by
  classical
  ext i k
  rw [matW_append, Matrix.mul_apply]
  simp only [blk, Matrix.of_apply]
  by_cases hik : Comp M Γ i k
  · rw [if_pos hik, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hil : Comp M Γ i l
    · rw [if_pos hil, if_pos (hil.symm'.trans' hik)]
    · rw [if_neg hil, zero_mul]
      by_contra h0
      have h1 : 0 < matW M u i l := Nat.pos_of_ne_zero fun h => h0 (by rw [h, zero_mul])
      have h2 : 0 < matW M v l k := Nat.pos_of_ne_zero fun h => h0 (by rw [h, mul_zero])
      exact hil ⟨⟨u, hu, h1⟩, Reach.trans ⟨v, hv, h2⟩ hik.2⟩
  · rw [if_neg hik]
    symm
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hil : Comp M Γ i l
    · by_cases hlk : Comp M Γ l k
      · exact absurd (hil.trans' hlk) hik
      · rw [if_neg hlk, mul_zero]
    · rw [if_neg hil, zero_mul]

/-- Matrices of at least one. -/
theorem blk_eq_one (hdiag : ∀ w : List ℕ, (∀ a ∈ w, a ∈ Γ) → ∀ i, matW M w i i ≤ 1) {w : List ℕ}
    (hw : ∀ a ∈ w, a ∈ Γ) (h1 : EntryLe 1 (matW M w)) : blk M Γ (matW M w) = 1 := by
  classical
  ext i j
  simp only [blk, Matrix.of_apply]
  by_cases hij : Comp M Γ i j
  · rw [if_pos hij]
    have h2 := congrFun (congrFun (cut_eq_one M Γ hdiag i hw h1) i) j
    simp only [cut, Matrix.of_apply] at h2
    rwa [if_pos ⟨Comp.refl' M Γ i, hij⟩] at h2
  · rw [if_neg hij, Matrix.one_apply_ne]
    rintro rfl
    exact hij (Comp.refl' M Γ i)

theorem blk_mono {A B : Matrix (Fin D) (Fin D) ℕ} (h : EntryLe A B) :
    EntryLe (blk M Γ A) (blk M Γ B) := by
  classical
  intro i j
  simp only [blk, Matrix.of_apply]
  split_ifs
  · exact h i j
  · exact le_rfl

theorem blk_diag (A : Matrix (Fin D) (Fin D) ℕ) (i : Fin D) : blk M Γ A i i = A i i := by
  classical
  simp only [blk, Matrix.of_apply]
  rw [if_pos (Comp.refl' M Γ i)]

theorem comp_of_blk {A : Matrix (Fin D) (Fin D) ℕ} {i j : Fin D} (h : blk M Γ A i j ≠ 0) :
    Comp M Γ i j := by
  classical
  by_contra hij
  refine h ?_
  simp only [blk, Matrix.of_apply]
  rw [if_neg hij]

theorem blk_full (h : ∀ i j, Comp M Γ i j) (A : Matrix (Fin D) (Fin D) ℕ) : blk M Γ A = A := by
  classical
  ext i j
  simp only [blk, Matrix.of_apply]
  rw [if_pos (h i j)]

end Blocks

theorem EntryLe.antisymm {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℕ} (h1 : EntryLe A B)
    (h2 : EntryLe B A) : A = B := by
  ext i j
  exact le_antisymm (h1 i j) (h2 i j)

/-! ## Matrices over the natural numbers with an inverse -/

section Permutations

variable {D : ℕ}

/-- A matrix over the natural numbers with an inverse over the natural numbers has one entry one in each
row and zeros elsewhere. -/
theorem exists_map_of_inverse {A B : Matrix (Fin D) (Fin D) ℕ} (h1 : A * B = 1) (h2 : B * A = 1) :
    ∃ f : Fin D → Fin D, ∀ i j, A i j = if f i = j then 1 else 0 := by
  have hex : ∀ i, ∃ j, A i j * B j i ≠ 0 := by
    intro i
    by_contra hall
    push_neg at hall
    have h3 := congrFun (congrFun h1 i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_zero fun j _ => hall j] at h3
    exact absurd h3 (by decide)
  choose f hf using hex
  have hB : ∀ i, B (f i) i ≠ 0 := fun i h => hf i (by rw [h, mul_zero])
  have hz : ∀ i k, f i ≠ k → A i k = 0 := by
    intro i k hk
    have h3 := congrFun (congrFun h2 (f i)) k
    rw [Matrix.mul_apply, Matrix.one_apply_ne hk] at h3
    have h4 := (Finset.sum_eq_zero_iff.1 h3) i (Finset.mem_univ i)
    exact (Nat.mul_eq_zero.1 h4).resolve_left (hB i)
  refine ⟨f, fun i j => ?_⟩
  by_cases hj : f i = j
  · rw [if_pos hj]
    subst hj
    have h3 := congrFun (congrFun h1 i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single (f i)] at h3
    · exact Nat.eq_one_of_mul_eq_one_right h3
    · intro k _ hk
      rw [hz i k (Ne.symm hk), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hj, hz i j hj]

/-- Letters for all permutations of `D` points, up to a letter `o` of matrix at least one, act on
`D` coordinates. If no permutation other than the identity has all diagonal entries positive, the letter
`o` has the identity matrix, each permutation letter has a permutation matrix, and the action is
transitive. -/
theorem full_action {M : ℕ → Matrix (Fin D) (Fin D) ℕ} {Γ : List ℕ}
    (hdiag : ∀ w : List ℕ, (∀ a ∈ w, a ∈ Γ) → ∀ i, matW M w i i ≤ 1)
    {o : ℕ} (ho : o ∈ Γ) {g : Equiv.Perm (Fin D) → ℕ} (hg : ∀ σ, g σ ∈ Γ)
    (h1 : EntryLe 1 (matW M [o]))
    (h2 : ∀ σ τ, EntryLe (matW M [g (σ * τ)]) (matW M [o, g σ, g τ]))
    (h3 : ∀ σ τ, EntryLe (matW M [g σ, g τ]) (matW M [o, g (σ * τ)]))
    (h4 : EntryLe 1 (matW M [o, g 1]))
    (h5 : ∀ σ, σ ≠ 1 → ¬ ∀ i, 1 ≤ M (g σ) i i) :
    M o = 1 ∧ ∃ f : Equiv.Perm (Fin D) → Fin D → Fin D,
      (∀ σ i j, M (g σ) i j = if f σ i = j then 1 else 0) ∧ (∀ σ, Function.Injective (f σ)) ∧
        ∀ i j, ∃ σ, f σ i = j := by
  have s1 : ∀ {a : ℕ}, a ∈ Γ → ∀ b ∈ [a], b ∈ Γ := fun ha b hb => by
    rw [List.mem_singleton] at hb
    exact hb ▸ ha
  have hoB : blk M Γ (matW M [o]) = 1 := blk_eq_one hdiag (s1 ho) h1
  have cons : ∀ {a : ℕ} {w : List ℕ}, a ∈ Γ → (∀ b ∈ w, b ∈ Γ) →
      blk M Γ (matW M (a :: w)) = blk M Γ (matW M [a]) * blk M Γ (matW M w) := fun ha hw =>
    blk_append (u := [_]) (s1 ha) hw
  have hw1 : ∀ σ, ∀ b ∈ [g σ], b ∈ Γ := fun σ => s1 (hg σ)
  have hw2 : ∀ σ τ, ∀ b ∈ [g σ, g τ], b ∈ Γ := fun σ τ b hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hg σ
    · exact hw1 τ b hb
  have hmul : ∀ σ τ, blk M Γ (matW M [g σ]) * blk M Γ (matW M [g τ]) =
      blk M Γ (matW M [g (σ * τ)]) := by
    intro σ τ
    have e1 : blk M Γ (matW M [g σ, g τ]) = blk M Γ (matW M [g σ]) * blk M Γ (matW M [g τ]) :=
      cons (hg σ) (hw1 τ)
    have e2 : blk M Γ (matW M [o, g σ, g τ]) = blk M Γ (matW M [g σ]) * blk M Γ (matW M [g τ]) := by
      rw [cons ho (hw2 σ τ), hoB, one_mul, e1]
    have e3 : blk M Γ (matW M [o, g (σ * τ)]) = blk M Γ (matW M [g (σ * τ)]) := by
      rw [cons ho (hw1 _), hoB, one_mul]
    refine EntryLe.antisymm ?_ ?_
    · have h6 := blk_mono (M := M) (Γ := Γ) (h3 σ τ)
      rwa [e1, e3] at h6
    · have h6 := blk_mono (M := M) (Γ := Γ) (h2 σ τ)
      rwa [e2] at h6
  have hone : blk M Γ (matW M [g 1]) = 1 := by
    have h6 : blk M Γ (matW M [o, g 1]) = 1 := blk_eq_one hdiag (fun b hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ho
      · exact hw1 1 b hb) h4
    rwa [cons ho (hw1 1), hoB, one_mul] at h6
  have hf : ∀ σ, ∃ f : Fin D → Fin D, ∀ i j, blk M Γ (matW M [g σ]) i j = if f i = j then 1 else 0 :=
    fun σ => exists_map_of_inverse (B := blk M Γ (matW M [g σ⁻¹]))
      (by rw [hmul, mul_inv_cancel, hone]) (by rw [hmul, inv_mul_cancel, hone])
  choose f hf using hf
  have fmul : ∀ σ τ i, f (σ * τ) i = f τ (f σ i) := by
    intro σ τ i
    have h6 := congrFun (congrFun (hmul σ τ) i) (f τ (f σ i))
    rw [Matrix.mul_apply, Finset.sum_eq_single (f σ i), hf, hf, hf, if_pos rfl, if_pos rfl] at h6
    · by_contra hne
      rw [if_neg hne] at h6
      exact absurd h6 (by decide)
    · intro k _ hk
      rw [hf σ, if_neg (Ne.symm hk), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have fone : ∀ i, f 1 i = i := by
    intro i
    by_contra hne
    have h6 := hf 1 i i
    rw [hone, Matrix.one_apply_eq, if_neg hne] at h6
    exact absurd h6 (by decide)
  have fid : ∀ σ, (∀ i, f σ i = i) → σ = 1 := by
    intro σ hσ
    by_contra hne
    refine h5 σ hne fun i => ?_
    have h6 := hf σ i i
    rw [blk_diag, if_pos (hσ i), matW_single] at h6
    exact le_of_eq h6.symm
  let F : Equiv.Perm (Fin D) → Equiv.Perm (Fin D) := fun σ =>
    ⟨f σ, f σ⁻¹, fun i => by rw [← fmul, mul_inv_cancel, fone],
      fun i => by rw [← fmul, inv_mul_cancel, fone]⟩
  have Finj : Function.Injective F := by
    intro σ τ h
    have h6 : ∀ i, f σ i = f τ i := fun i => congrArg (fun π : Equiv.Perm (Fin D) => π i) h
    have h7 : σ * τ⁻¹ = 1 := fid _ fun i => by rw [fmul, h6, ← fmul, mul_inv_cancel, fone]
    exact mul_inv_eq_one.1 h7
  have Fsurj : Function.Surjective F := Finite.surjective_of_injective Finj
  have htrans : ∀ i j, ∃ σ, f σ i = j := by
    intro i j
    obtain ⟨σ, hσ⟩ := Fsurj (Equiv.swap i j)
    refine ⟨σ, ?_⟩
    have h6 := congrArg (fun π : Equiv.Perm (Fin D) => π i) hσ
    exact h6.trans (Equiv.swap_apply_left i j)
  have hcomp : ∀ i j, Comp M Γ i j := by
    intro i j
    obtain ⟨σ, hσ⟩ := htrans i j
    refine comp_of_blk (A := matW M [g σ]) ?_
    rw [hf, if_pos hσ]
    decide
  refine ⟨?_, f, fun σ i j => ?_, fun σ => (F σ).injective, htrans⟩
  · rw [blk_full hcomp, matW_single] at hoB
    exact hoB
  · rw [← hf, blk_full hcomp, matW_single]

/-- A matrix that commutes with the matrices of a transitive action by permutations has the same
sum in each column. -/
theorem col_const {X : Matrix (Fin D) (Fin D) ℕ} {ι : Type*} {P : ι → Matrix (Fin D) (Fin D) ℕ}
    {f : ι → Fin D → Fin D} (hP : ∀ σ i j, P σ i j = if f σ i = j then 1 else 0)
    (hinj : ∀ σ, Function.Injective (f σ)) (htrans : ∀ i j, ∃ σ, f σ i = j)
    (hcomm : ∀ σ, X * P σ = P σ * X) (j j' : Fin D) : ∑ i, X i j = ∑ i, X i j' := by
  obtain ⟨σ, hσ⟩ := htrans j j'
  have h1 : ∀ i, X i j = X (f σ i) j' := by
    intro i
    have h2 := congrFun (congrFun (hcomm σ) i) j'
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single j, Finset.sum_eq_single (f σ i),
      hP, hP, if_pos hσ, if_pos rfl, mul_one, one_mul] at h2
    · exact h2
    · intro k _ hk
      rw [hP, if_neg (Ne.symm hk), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      rw [hP, if_neg (fun h => hk (hinj σ (h.trans hσ.symm))), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  exact Function.Bijective.sum_comp (Finite.injective_iff_bijective.1 (hinj σ)) fun i => X i j'

theorem sum_mulVec_of_col {X : Matrix (Fin D) (Fin D) ℕ} {κ : ℕ} (h : ∀ j, ∑ i, X i j = κ)
    (v : Fin D → ℕ) : ∑ i, (X *ᵥ v) i = κ * ∑ j, v j := by
  show ∑ i, ∑ j, X i j * v j = _
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, h j]

end Permutations

/-! ## Equations and the string system -/

/-- A list of equations `y = 1 + w` and a list of equations `u = w` between products of unknowns. -/
abbrev Eqs := List (ℕ × List ℕ) × List (List ℕ × List ℕ)

/-- The assignment `m` solves all equations. -/
def Solves (m : ℕ → ℕ) (E : Eqs) : Prop :=
  (∀ r ∈ E.1, m r.1 = 1 + (r.2.map m).prod) ∧ ∀ r ∈ E.2, (r.1.map m).prod = (r.2.map m).prod

/-- The unknowns of the equations. -/
def vars (E : Eqs) : List ℕ := E.1.flatMap (fun r => r.1 :: r.2) ++ E.2.flatMap fun r => r.1 ++ r.2

/-- The letters: three letters `t` that bound the growth, the letters `o` and `e` of matrix one, two
letters `a` and `c`, three letters for each permutation of the coordinates, one letter for each unknown. -/
inductive Lt (D : ℕ) : Type
  | t | t1 | t2 | o | e | a | c
  | g (σ : Equiv.Perm (Fin D)) | p (σ : Equiv.Perm (Fin D)) | q (σ : Equiv.Perm (Fin D))
  | v (k : ℕ)

section Rules

variable {D : ℕ}

/-- The number of a permutation. -/
noncomputable def ix (σ : Equiv.Perm (Fin D)) : ℕ := (Fintype.equivFin (Equiv.Perm (Fin D)) σ : ℕ)

/-- The number of all permutations. -/
def nP (D : ℕ) : ℕ := Fintype.card (Equiv.Perm (Fin D))

theorem ix_lt (σ : Equiv.Perm (Fin D)) : ix σ < nP D := (Fintype.equivFin (Equiv.Perm (Fin D)) σ).isLt

theorem ix_inj {σ τ : Equiv.Perm (Fin D)} (h : ix σ = ix τ) : σ = τ :=
  (Fintype.equivFin (Equiv.Perm (Fin D))).injective (Fin.ext h)

/-- The number of a letter. -/
noncomputable def cd : Lt D → ℕ
  | .t => 0
  | .t1 => 1
  | .t2 => 2
  | .o => 3
  | .e => 4
  | .a => 5
  | .c => 6
  | .g σ => 7 + 3 * ix σ
  | .p σ => 8 + 3 * ix σ
  | .q σ => 9 + 3 * ix σ
  | .v k => 7 + 3 * nP D + k

theorem cd_injective : Function.Injective (cd (D := D)) := by
  intro x y h
  rcases x with _ | _ | _ | _ | _ | _ | _ | σ | σ | σ | k <;>
    rcases y with _ | _ | _ | _ | _ | _ | _ | τ | τ | τ | l <;> simp only [cd] at h <;>
    first
    | rfl
    | omega
    | (have h1 := ix_lt σ; omega)
    | (have h1 := ix_lt τ; omega)
    | (have h1 : σ = τ := ix_inj (by omega)
       subst h1
       rfl)
    | (have h1 : k = l := by omega
       subst h1
       rfl)

/-- A rule in letters. -/
abbrev Rl (D : ℕ) := List (Lt D) × List (Lt D)

/-- The growth rules for a letter. -/
def tRules (b : Lt D) : List (Rl D) := [([.t, b], [.t1]), ([.t1], [b, .t2]), ([.t2], [b, .t])]

/-- All permutations. -/
noncomputable def perms (D : ℕ) : List (Equiv.Perm (Fin D)) := (Finset.univ : Finset _).toList

theorem mem_perms (σ : Equiv.Perm (Fin D)) : σ ∈ perms D := Finset.mem_toList.2 (Finset.mem_univ σ)

/-- The rules with a fixed number of letters. -/
def fewRules (D : ℕ) : List (Rl D) :=
  [([.t], []), ([.o], []), ([.e], []), ([.o, .g 1], []), ([.a, .c], [.c, .a, .e])]

/-- The rules for products of permutations. -/
def prodRules (σ τ : Equiv.Perm (Fin D)) : List (Rl D) :=
  [([.o, .g σ, .g τ], [.g (σ * τ)]), ([.o, .g (σ * τ)], [.g σ, .g τ])]

open Classical in
/-- The rule that fails if the letter of a permutation other than the identity fixes all coordinates. -/
noncomputable def testRules (σ : Equiv.Perm (Fin D)) : List (Rl D) :=
  if σ = 1 then [] else [([.p σ, .q σ], [.p σ, .g σ, .q σ])]

/-- The rules without unknowns. -/
noncomputable def baseRules (D : ℕ) : List (Rl D) :=
  tRules .o ++ ((perms D).flatMap (fun σ => tRules (.g σ)) ++ (fewRules D ++
    ((perms D).flatMap (fun σ => (perms D).flatMap fun τ => prodRules σ τ) ++
      (perms D).flatMap fun σ => testRules σ)))

/-- The rules for a letter that commutes with all permutations. -/
noncomputable def scRules (x : Lt D) : List (Rl D) :=
  ([.o, x], []) :: (perms D).flatMap fun σ =>
    [([.o, x, .g σ], [.g σ, x]), ([.o, .g σ, x], [x, .g σ])]

/-- The rules for an equation `u = w`. -/
def monoRules (r : List ℕ × List ℕ) : List (Rl D) :=
  [(.e :: r.1.map .v, r.2.map .v), (.e :: r.2.map .v, r.1.map .v)]

/-- The rules for an equation `y = 1 + w`. -/
def plusRules (r : ℕ × List ℕ) : List (Rl D) :=
  [(.o :: (r.2.map .v ++ [.v r.1]), .v r.1 :: r.2.map .v),
   (.o :: .v r.1 :: r.2.map .v, r.2.map .v ++ [.v r.1]),
   ([.o, .o, .o, .o] ++ (r.2.map .v ++ [.o, .o, .o, .v r.1]), .v r.1 :: ([.o, .o, .o] ++ r.2.map .v)),
   (.o :: .v r.1 :: ([.o, .o, .o] ++ r.2.map .v), [.o, .o, .o] ++ (r.2.map .v ++ [.o, .o, .o, .v r.1]))]

/-- The rules for the letters `a`, `c` and the unknowns. -/
noncomputable def allSc (D : ℕ) (E : Eqs) : List (Rl D) :=
  scRules .a ++ (scRules .c ++ (vars E).flatMap fun k => scRules (.v k))

/-- All rules in letters. -/
noncomputable def lRules (D : ℕ) (E : Eqs) : List (Rl D) :=
  baseRules D ++ (allSc D E ++ (E.1.flatMap plusRules ++ E.2.flatMap monoRules))

/-- The string rewriting system of the equations for the dimension `D`. -/
noncomputable def fixSys (D : ℕ) (E : Eqs) : List (List ℕ × List ℕ) :=
  (lRules D E).map fun r => (r.1.map cd, r.2.map cd)

variable {E : Eqs}

theorem mem_base {r : Rl D} (h : r ∈ baseRules D) : r ∈ lRules D E := List.mem_append_left _ h

theorem mem_sc {r : Rl D} (h : r ∈ allSc D E) : r ∈ lRules D E :=
  List.mem_append_right _ (List.mem_append_left _ h)

theorem mem_plus {r : Rl D} {q : ℕ × List ℕ} (hq : q ∈ E.1) (h : r ∈ plusRules q) : r ∈ lRules D E :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨q, hq, h⟩)))

theorem mem_mono {r : Rl D} {q : List ℕ × List ℕ} (hq : q ∈ E.2) (h : r ∈ monoRules q) :
    r ∈ lRules D E :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨q, hq, h⟩)))

theorem mem_few {r : Rl D} (h : r ∈ fewRules D) : r ∈ baseRules D :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))

theorem mem_prod {r : Rl D} {σ τ : Equiv.Perm (Fin D)} (h : r ∈ prodRules σ τ) : r ∈ baseRules D :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨σ, mem_perms σ, List.mem_flatMap.2 ⟨τ, mem_perms τ, h⟩⟩))))

theorem mem_test {r : Rl D} {σ : Equiv.Perm (Fin D)} (h : r ∈ testRules σ) : r ∈ baseRules D :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨σ, mem_perms σ, h⟩))))

theorem mem_tg {r : Rl D} {σ : Equiv.Perm (Fin D)} (h : r ∈ tRules (.g σ)) : r ∈ baseRules D :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨σ, mem_perms σ, h⟩))

theorem mem_to {r : Rl D} (h : r ∈ tRules (.o : Lt D)) : r ∈ baseRules D := List.mem_append_left _ h

theorem mem_scv {r : Rl D} {k : ℕ} (hk : k ∈ vars E) (h : r ∈ scRules (.v k)) : r ∈ allSc D E :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, hk, h⟩))

/-- A property of all rules follows from the property for each kind of rule. -/
theorem forall_base {P : Rl D → Prop} (h1 : ∀ r ∈ tRules (.o : Lt D), P r)
    (h2 : ∀ σ, ∀ r ∈ tRules (.g σ : Lt D), P r) (h3 : ∀ r ∈ fewRules D, P r)
    (h4 : ∀ σ τ : Equiv.Perm (Fin D), ∀ r ∈ prodRules σ τ, P r)
    (h5 : ∀ σ : Equiv.Perm (Fin D), σ ≠ 1 → P ([.p σ, .q σ], [.p σ, .g σ, .q σ])) :
    ∀ r ∈ baseRules D, P r := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · exact h1 r hr
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨σ, _, hr⟩ := List.mem_flatMap.1 hr
    exact h2 σ r hr
  rcases List.mem_append.1 hr with hr | hr
  · exact h3 r hr
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨σ, _, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨τ, _, hr⟩ := List.mem_flatMap.1 hr
    exact h4 σ τ r hr
  · obtain ⟨σ, _, hr⟩ := List.mem_flatMap.1 hr
    unfold testRules at hr
    split_ifs at hr with hσ
    · exact absurd hr List.not_mem_nil
    · rw [List.mem_singleton] at hr
      subst hr
      exact h5 σ hσ

theorem forall_sc {P : Rl D → Prop} (h : ∀ x : Lt D, (x = .a ∨ x = .c ∨ ∃ k ∈ vars E, x = .v k) →
    ∀ r ∈ scRules x, P r) : ∀ r ∈ allSc D E, P r := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · exact h _ (Or.inl rfl) r hr
  rcases List.mem_append.1 hr with hr | hr
  · exact h _ (Or.inr (Or.inl rfl)) r hr
  · obtain ⟨k, hk, hr⟩ := List.mem_flatMap.1 hr
    exact h _ (Or.inr (Or.inr ⟨k, hk, rfl⟩)) r hr

theorem forall_scRules {P : Rl D → Prop} {x : Lt D} (h1 : P ([.o, x], []))
    (h2 : ∀ σ, P ([.o, x, .g σ], [.g σ, x])) (h3 : ∀ σ, P ([.o, .g σ, x], [x, .g σ])) :
    ∀ r ∈ scRules x, P r := by
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact h1
  · obtain ⟨σ, _, hr⟩ := List.mem_flatMap.1 hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact h2 σ
    · rw [List.mem_singleton] at hr
      subst hr
      exact h3 σ

end Rules

/-! ## A solution gives an orientation -/

section Backward

variable {d : ℕ} (m : ℕ → ℕ) (γ : ℕ)

open Classical in
/-- A coordinate that the permutation moves, if there is one. -/
noncomputable def pt (σ : Equiv.Perm (Fin (d + 1))) : Fin (d + 1) :=
  if h : ∃ i, σ i ≠ i then h.choose else 0

theorem pt_spec {σ : Equiv.Perm (Fin (d + 1))} (h : σ ≠ 1) : σ⁻¹ (pt σ) ≠ pt σ := by
  have hex : ∃ i, σ i ≠ i := by
    by_contra hall
    push_neg at hall
    exact h (Equiv.ext hall)
  intro h1
  have h2 : σ (pt σ) = pt σ := by
    conv_lhs => rw [← h1]
    exact Equiv.Perm.apply_inv_self σ _
  unfold pt at h2
  rw [dif_pos hex] at h2
  exact hex.choose_spec h2

/-- The matrix of a letter. -/
noncomputable def fm : Lt (d + 1) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ
  | .t | .t1 | .t2 => Matrix.of fun _ _ => 2 * γ + 3
  | .o | .e | .c => 1
  | .a => Matrix.diagonal fun _ => 2
  | .g σ => Matrix.of fun i j => if σ j = i then 1 else 0
  | .p σ => Matrix.of fun _ j => (if j = pt σ then d + 2 else 0) + 1
  | .q _ => Matrix.of fun _ _ => 1
  | .v k => Matrix.diagonal fun _ => m k

/-- The vector of a letter. -/
noncomputable def fc : Lt (d + 1) → Fin (d + 1) → ℕ
  | .t => fun _ => 1
  | .t1 => fun _ => 2 * γ + 3
  | .t2 => fun _ => γ + 2
  | .o => fun _ => γ
  | .e => fun _ => 1
  | .a => fun _ => 0
  | .c => fun _ => 3
  | .g _ => fun _ => 1
  | .p _ => fun _ => 0
  | .q σ => fun i => if i = pt σ then 2 else 0
  | .v _ => fun _ => 0

/-- The function of a letter. -/
noncomputable def act : Lt (d + 1) → (Fin (d + 1) → ℕ) → Fin (d + 1) → ℕ
  | .t, v, _ => (2 * γ + 3) * ∑ j, v j + 1
  | .t1, v, _ => (2 * γ + 3) * ∑ j, v j + (2 * γ + 3)
  | .t2, v, _ => (2 * γ + 3) * ∑ j, v j + (γ + 2)
  | .o, v, i => v i + γ
  | .e, v, i => v i + 1
  | .a, v, i => 2 * v i
  | .c, v, i => v i + 3
  | .g σ, v, i => v (σ⁻¹ i) + 1
  | .p σ, v, _ => (d + 2) * v (pt σ) + ∑ j, v j
  | .q σ, v, i => ∑ j, v j + if i = pt σ then 2 else 0
  | .v k, v, i => m k * v i

theorem fm_act (x : Lt (d + 1)) (v : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    (fm m γ x *ᵥ v + fc γ x) i = act m γ x v i := by
  rw [Pi.add_apply]
  cases x with
  | t =>
    show (∑ j, (2 * γ + 3) * v j) + 1 = (2 * γ + 3) * ∑ j, v j + 1
    rw [Finset.mul_sum]
  | t1 =>
    show (∑ j, (2 * γ + 3) * v j) + (2 * γ + 3) = (2 * γ + 3) * ∑ j, v j + (2 * γ + 3)
    rw [Finset.mul_sum]
  | t2 =>
    show (∑ j, (2 * γ + 3) * v j) + (γ + 2) = (2 * γ + 3) * ∑ j, v j + (γ + 2)
    rw [Finset.mul_sum]
  | o => exact congrArg (· + γ) (congrFun (Matrix.one_mulVec v) i)
  | e => exact congrArg (· + 1) (congrFun (Matrix.one_mulVec v) i)
  | c => exact congrArg (· + 3) (congrFun (Matrix.one_mulVec v) i)
  | a => exact Matrix.mulVec_diagonal (fun _ => 2) v i
  | v k => exact Matrix.mulVec_diagonal (fun _ => m k) v i
  | g σ =>
    refine congrArg (· + 1) ?_
    show ∑ j, (if σ j = i then 1 else 0) * v j = v (σ⁻¹ i)
    rw [Finset.sum_eq_single (σ⁻¹ i)]
    · rw [if_pos (Equiv.Perm.apply_inv_self σ i), one_mul]
    · intro j _ hj
      rw [if_neg (fun h => hj (Equiv.Perm.eq_inv_iff_eq.2 h)), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  | p σ =>
    show (∑ j, ((if j = pt σ then d + 2 else 0) + 1) * v j) + 0 = (d + 2) * v (pt σ) + ∑ j, v j
    rw [add_zero, Finset.sum_congr rfl fun j _ => add_mul _ 1 (v j), Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => one_mul _)
    rw [Finset.sum_eq_single (pt σ)]
    · rw [if_pos rfl]
    · intro j _ hj
      rw [if_neg hj, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  | q σ =>
    refine congrArg₂ (· + ·) ?_ rfl
    show ∑ j, 1 * v j = ∑ j, v j
    exact Finset.sum_congr rfl fun j _ => one_mul _

/-- The value of a word of letters. -/
noncomputable def ev (w : List (Lt (d + 1))) (v : Fin (d + 1) → ℕ) : Fin (d + 1) → ℕ :=
  w.foldr (act m γ) v

/-- The interpretation. -/
noncomputable def fI : Interpretation ℕ strSig (d + 1) where
  mat a _ := Function.extend cd (fm m γ) 1 a
  const a := Function.extend cd (fc γ) 0 a

theorem lmat_fI (x : Lt (d + 1)) : lmat (fI m γ) (cd x) = fm m γ x :=
  cd_injective.extend_apply _ _ x

theorem lvec_fI (x : Lt (d + 1)) : lvec (fI (d := d) m γ) (cd x) = fc γ x :=
  cd_injective.extend_apply _ _ x

theorem fI_eval (α : Unit → Fin (d + 1) → ℕ) (w : List (Lt (d + 1))) :
    (fI m γ).eval α (strT (w.map cd)) = ev m γ w (α ()) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    show (fI m γ).eval α (strT (cd x :: w.map cd)) = act m γ x (ev m γ w (α ()))
    rw [eval_strT_cons, ih, lmat_fI, lvec_fI]
    funext i
    exact fm_act m γ x _ i

theorem ev_append (u w : List (Lt (d + 1))) (v : Fin (d + 1) → ℕ) :
    ev m γ (u ++ w) v = ev m γ u (ev m γ w v) := List.foldr_append

theorem ev_vars (w : List ℕ) (v : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    ev m γ (w.map .v) v i = (w.map m).prod * v i := by
  induction w with
  | nil => exact (one_mul _).symm
  | cons k w ih =>
    show m k * ev m γ (w.map .v) v i = _
    rw [ih, List.map_cons, List.prod_cons, mul_assoc]

theorem sum_add_const (v : Fin (d + 1) → ℕ) (c : ℕ) : ∑ j, (v j + c) = ∑ j, v j + (d + 1) * c := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem sum_perm (σ : Equiv.Perm (Fin (d + 1))) (v : Fin (d + 1) → ℕ) :
    ∑ j, (v (σ⁻¹ j) + 1) = ∑ j, v j + (d + 1) := by
  rw [sum_add_const (fun j => v (σ⁻¹ j)) 1, mul_one, Equiv.sum_comp σ⁻¹ v]

variable {m γ}

/-- The rule lowers every coordinate for every value of the variable. -/
def Low (m : ℕ → ℕ) (γ : ℕ) (r : Rl (d + 1)) : Prop := ∀ v i, ev m γ r.2 v i < ev m γ r.1 v i

theorem low_t {b : Lt (d + 1)} {c : ℕ} (_hγ : 2 ≤ γ) (hc : 1 ≤ c) (hcγ : c ≤ γ)
    (h1 : ∀ v, ∑ j, act m γ b v j = ∑ j, v j + (d + 1) * c)
    (h2 : ∀ n i, act m γ b (fun _ => n) i = n + c) : ∀ r ∈ tRules b, Low m γ r := by
  intro r hr
  simp only [tRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> intro v i
  · show (2 * γ + 3) * ∑ j, v j + (2 * γ + 3) < (2 * γ + 3) * ∑ j, act m γ b v j + 1
    rw [h1, mul_add]
    have h3 : (2 * γ + 3) * 1 ≤ (2 * γ + 3) * ((d + 1) * c) :=
      Nat.mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos d) hc)
    omega
  · show act m γ b (fun _ => (2 * γ + 3) * ∑ j, v j + (γ + 2)) i < (2 * γ + 3) * ∑ j, v j + (2 * γ + 3)
    rw [h2]
    omega
  · show act m γ b (fun _ => (2 * γ + 3) * ∑ j, v j + 1) i < (2 * γ + 3) * ∑ j, v j + (γ + 2)
    rw [h2]
    omega

theorem low_base (hγ : 2 ≤ γ) : ∀ r ∈ baseRules (d + 1), Low m γ r := by
  refine forall_base ?_ ?_ ?_ ?_ ?_
  · exact low_t hγ (by omega) le_rfl (fun v => sum_add_const v γ) fun n i => rfl
  · intro σ
    exact low_t hγ le_rfl (by omega) (fun v => by rw [mul_one]; exact sum_perm σ v) fun n i => rfl
  · intro r hr
    simp only [fewRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> intro v i
    · show v i < (2 * γ + 3) * ∑ j, v j + 1
      have h1 : v i ≤ ∑ j, v j := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : 1 * ∑ j, v j ≤ (2 * γ + 3) * ∑ j, v j := Nat.mul_le_mul_right _ (by omega)
      omega
    · show v i < v i + γ
      omega
    · show v i < v i + 1
      omega
    · show v i < v ((1 : Equiv.Perm (Fin (d + 1)))⁻¹ i) + 1 + γ
      rw [inv_one, Equiv.Perm.one_apply]
      omega
    · show 2 * (v i + 1) + 3 < 2 * (v i + 3)
      omega
  · intro σ τ r hr
    simp only [prodRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> intro v i
    · show v ((σ * τ)⁻¹ i) + 1 < v (τ⁻¹ (σ⁻¹ i)) + 1 + 1 + γ
      rw [_root_.mul_inv_rev, Equiv.Perm.mul_apply]
      omega
    · show v (τ⁻¹ (σ⁻¹ i)) + 1 + 1 < v ((σ * τ)⁻¹ i) + 1 + γ
      rw [_root_.mul_inv_rev, Equiv.Perm.mul_apply]
      omega
  · intro σ hσ v i
    show (d + 2) * ((∑ j, v j + if σ⁻¹ (pt σ) = pt σ then 2 else 0) + 1) +
        ∑ j, ((∑ k, v k + if σ⁻¹ j = pt σ then 2 else 0) + 1) <
      (d + 2) * (∑ j, v j + if pt σ = pt σ then 2 else 0) + ∑ j, (∑ k, v k + if j = pt σ then 2 else 0)
    rw [sum_perm σ (fun j => ∑ k, v k + if j = pt σ then 2 else 0), if_neg (pt_spec hσ), if_pos rfl,
      add_zero, mul_add, mul_add]
    omega

theorem low_sc (hγ : 2 ≤ γ) {x : Lt (d + 1)} {k c : ℕ} (hk : 1 ≤ k) (hkγ : k ≤ γ)
    (hx : ∀ v i, act m γ x v i = k * v i + c) : ∀ r ∈ scRules x, Low m γ r := by
  refine forall_scRules ?_ ?_ ?_
  · intro v i
    show v i < act m γ x v i + γ
    rw [hx]
    have h1 : 1 * v i ≤ k * v i := Nat.mul_le_mul_right _ hk
    omega
  · intro σ v i
    show act m γ x v (σ⁻¹ i) + 1 < act m γ x (fun j => v (σ⁻¹ j) + 1) i + γ
    rw [hx, hx, mul_add]
    omega
  · intro σ v i
    show act m γ x (fun j => v (σ⁻¹ j) + 1) i < act m γ x v (σ⁻¹ i) + 1 + γ
    rw [hx, hx, mul_add]
    omega

theorem low_plus (hγ : 1 ≤ γ) {r : ℕ × List ℕ} (h : m r.1 = 1 + (r.2.map m).prod) :
    ∀ ρ ∈ plusRules (D := d + 1) r, Low m γ ρ := by
  intro ρ hρ
  simp only [plusRules, List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl | rfl | rfl <;> intro v i
  · show m r.1 * ev m γ (r.2.map .v) v i < ev m γ (r.2.map .v ++ [.v r.1]) v i + γ
    rw [ev_append, ev_vars, ev_vars]
    show m r.1 * _ < _ * (m r.1 * v i) + γ
    rw [mul_left_comm]
    omega
  · show ev m γ (r.2.map .v ++ [.v r.1]) v i < m r.1 * ev m γ (r.2.map .v) v i + γ
    rw [ev_append, ev_vars, ev_vars]
    show _ * (m r.1 * v i) < m r.1 * _ + γ
    rw [mul_left_comm]
    omega
  · show m r.1 * (ev m γ (r.2.map .v) v i + γ + γ + γ) <
      ev m γ (r.2.map .v ++ [.o, .o, .o, .v r.1]) v i + γ + γ + γ + γ
    rw [ev_append, ev_vars, ev_vars, h]
    show (1 + _) * _ < _ * (m r.1 * v i + γ + γ + γ) + γ + γ + γ + γ
    rw [h]
    generalize (r.2.map m).prod = W
    have h1 : W * ((1 + W) * v i + γ + γ + γ) + γ + γ + γ + γ =
        (1 + W) * (W * v i + γ + γ + γ) + γ := by ring
    omega
  · show ev m γ (r.2.map .v ++ [.o, .o, .o, .v r.1]) v i + γ + γ + γ <
      m r.1 * (ev m γ (r.2.map .v) v i + γ + γ + γ) + γ
    rw [ev_append, ev_vars, ev_vars, h]
    show _ * (m r.1 * v i + γ + γ + γ) + γ + γ + γ < (1 + _) * _ + γ
    rw [h]
    generalize (r.2.map m).prod = W
    have h1 : W * ((1 + W) * v i + γ + γ + γ) + γ + γ + γ =
        (1 + W) * (W * v i + γ + γ + γ) := by ring
    omega

theorem low_mono {r : List ℕ × List ℕ} (h : (r.1.map m).prod = (r.2.map m).prod) :
    ∀ ρ ∈ monoRules (D := d + 1) r, Low m γ ρ := by
  intro ρ hρ
  simp only [monoRules, List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl <;> intro v i
  · show ev m γ (r.2.map .v) v i < ev m γ (r.1.map .v) v i + 1
    rw [ev_vars, ev_vars, h]
    omega
  · show ev m γ (r.1.map .v) v i < ev m γ (r.2.map .v) v i + 1
    rw [ev_vars, ev_vars, h]
    omega

/-- All rules but the rules of the equations `u = w` lower every coordinate. -/
theorem low_of_plus {E : Eqs} (hγ : 2 ≤ γ) (hm : ∀ k, 1 ≤ m k) (hv : ∀ k ∈ vars E, m k ≤ γ)
    (h : ∀ r ∈ E.1, m r.1 = 1 + (r.2.map m).prod) {ρ : Rl (d + 1)}
    (hρ : ρ ∈ baseRules (d + 1) ∨ ρ ∈ allSc (d + 1) E ∨ ρ ∈ E.1.flatMap plusRules) : Low m γ ρ := by
  rcases hρ with hρ | hρ | hρ
  · exact low_base hγ ρ hρ
  · refine forall_sc (E := E) (fun x hx => ?_) ρ hρ
    rcases hx with rfl | rfl | ⟨k, hk, rfl⟩
    · exact low_sc hγ (k := 2) (c := 0) (by omega) hγ fun v i => rfl
    · exact low_sc hγ (k := 1) (c := 3) le_rfl (by omega) fun v i => by rw [one_mul]; rfl
    · exact low_sc hγ (k := m k) (c := 0) (hm k) (hv k hk) fun v i => rfl
  · obtain ⟨r, hr, hρ⟩ := List.mem_flatMap.1 hρ
    exact low_plus (by omega) (h r hr) ρ hρ

/-- A bound for the values of the unknowns. -/
def bnd (m : ℕ → ℕ) (E : Eqs) : ℕ := 2 + ((vars E).map m).sum

theorem le_bnd {E : Eqs} {k : ℕ} (hk : k ∈ vars E) : m k ≤ bnd m E :=
  (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hk)).trans (Nat.le_add_left _ _)

/-- A solution in positive numbers gives an interpretation that lowers every coordinate for every
rule. -/
theorem low_of_solves {E : Eqs} (hm : ∀ k, 1 ≤ m k) (h : Solves m E) :
    ∀ ρ ∈ lRules (d + 1) E, Low m (bnd m E) ρ := by
  have hγ : 2 ≤ bnd m E := Nat.le_add_right _ _
  intro ρ hρ
  rcases List.mem_append.1 hρ with hρ | hρ
  · exact low_of_plus hγ hm (fun k hk => le_bnd hk) h.1 (Or.inl hρ)
  rcases List.mem_append.1 hρ with hρ | hρ
  · exact low_of_plus hγ hm (fun k hk => le_bnd hk) h.1 (Or.inr (Or.inl hρ))
  rcases List.mem_append.1 hρ with hρ | hρ
  · exact low_of_plus hγ hm (fun k hk => le_bnd hk) h.1 (Or.inr (Or.inr hρ))
  · obtain ⟨r, hr, hρ⟩ := List.mem_flatMap.1 hρ
    exact low_mono (h.2 r hr) ρ hρ

theorem low_eval {ρ : Rl (d + 1)} (h : Low m γ ρ) (α : Unit → Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    (fI m γ).eval α (strT (ρ.2.map cd)) i < (fI m γ).eval α (strT (ρ.1.map cd)) i := by
  rw [fI_eval, fI_eval]
  exact h (α ()) i

/-- Every row and every column of every matrix has an entry of at least one. -/
theorem fI_entries (hm : ∀ k, 1 ≤ m k) (a : ℕ) (i : Fin (d + 1)) :
    (∃ j, 1 ≤ lmat (fI (d := d) m γ) a i j) ∧ ∃ j, 1 ≤ lmat (fI (d := d) m γ) a j i := by
  have key : ∀ A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ, 1 ≤ A i i →
      (∃ j, 1 ≤ A i j) ∧ ∃ j, 1 ≤ A j i := fun A h => ⟨⟨i, h⟩, ⟨i, h⟩⟩
  by_cases ha : ∃ x : Lt (d + 1), cd x = a
  · obtain ⟨x, rfl⟩ := ha
    rw [lmat_fI]
    have h1 : 1 ≤ (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) i i := le_of_eq (Matrix.one_apply_eq i).symm
    cases x with
    | t => exact key _ (show 1 ≤ 2 * γ + 3 by omega)
    | t1 => exact key _ (show 1 ≤ 2 * γ + 3 by omega)
    | t2 => exact key _ (show 1 ≤ 2 * γ + 3 by omega)
    | o => exact key _ h1
    | e => exact key _ h1
    | c => exact key _ h1
    | a => exact key _ (by
        show 1 ≤ Matrix.diagonal (fun _ => 2) i i
        rw [Matrix.diagonal_apply_eq]
        omega)
    | v k => exact key _ (by
        show 1 ≤ Matrix.diagonal (fun _ => m k) i i
        rw [Matrix.diagonal_apply_eq]
        exact hm k)
    | p σ => exact key _ (show 1 ≤ (if i = pt σ then d + 2 else 0) + 1 by omega)
    | q σ => exact key _ (le_refl 1)
    | g σ =>
      refine ⟨⟨σ⁻¹ i, ?_⟩, ⟨σ i, ?_⟩⟩
      · show 1 ≤ if σ (σ⁻¹ i) = i then 1 else 0
        rw [if_pos (Equiv.Perm.apply_inv_self σ i)]
      · show 1 ≤ if σ i = σ i then 1 else 0
        rw [if_pos rfl]
  · have h1 : lmat (fI (d := d) m γ) a = 1 := Function.extend_apply' _ _ _ ha
    rw [h1]
    exact key _ (le_of_eq (Matrix.one_apply_eq i).symm)

/-- Interpretation. The interpretation is monotone for the set of all coordinates, and it orients
all rules for every nonempty set of strict coordinates. -/
theorem orients_of_solves {E : Eqs} (hm : ∀ k, 1 ≤ m k) (h : Solves m E) :
    ∃ I : Interpretation ℕ strSig (d + 1), I.IsMonotone Set.univ ∧
      ∀ J : Set (Fin (d + 1)), J.Nonempty → ∀ ρ ∈ fixSys (d + 1) E,
        I.Orients J 1 (strT ρ.1) (strT ρ.2) := by
  refine ⟨fI m (bnd m E), fun a _ i _ => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := (fI_entries (γ := bnd m E) hm a i).2
    exact ⟨j, Set.mem_univ j, hj⟩
  · rintro J ⟨j, hj⟩ ρ hρ α
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hρ
    have h1 := low_eval (low_of_solves hm h r hr) α
    exact ⟨fun i => (h1 i).le, j, hj, h1 j⟩

end Backward

/-! ## An orientation gives a solution -/

section Forward

variable {D : ℕ} {E : Eqs}

theorem matW_pair (M : ℕ → Matrix (Fin D) (Fin D) ℕ) (a b : ℕ) : matW M [a, b] = M a * M b := by
  rw [matW_cons, matW_single]

theorem sum_one_mono {A B : Matrix (Fin D) (Fin D) ℕ} (h : EntryLe A B) :
    ∑ i, (A *ᵥ fun _ => 1) i ≤ ∑ i, (B *ᵥ fun _ => 1) i := by
  refine Finset.sum_le_sum fun i _ => ?_
  show ∑ j, A i j * 1 ≤ ∑ j, B i j * 1
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (h i j)

/-- If all diagonal entries of the matrix of `h` are positive, no interpretation orients `p q → p h q`. -/
theorem not_orients_pq {I : Interpretation ℕ strSig D} {J : Set (Fin D)} {δ : ℕ} (hδ : 0 < δ)
    {p q h : ℕ} (hone : ∀ i, 1 ≤ lmat I h i i) :
    ¬ I.Orients J δ (strT [p, q]) (strT [p, h, q]) := by
  intro ht
  obtain ⟨i, _, hi⟩ := (ht 0).2
  have hle : I.eval 0 (strT [p, q]) i ≤ I.eval 0 (strT [p, h, q]) i := by
    rw [eval_strT, eval_strT]
    simp only [Pi.zero_apply, Matrix.mulVec_zero, zero_add]
    show ∑ k, lmat I p i k * wvec I [q] k + lvec I p i ≤
      ∑ k, lmat I p i k * (∑ j, lmat I h k j * wvec I [q] j + lvec I h k) + lvec I p i
    refine Nat.add_le_add_right (Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ ?_) _
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => lmat I h k j * wvec I [q] j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    exact Nat.le_mul_of_pos_left _ (hone k)
  omega

/-- The sum of the coordinates of the vector of a word, computed from the column sums `κ` of the matrices
and the sums `s` of the vectors of its letters. -/
def lin (κ s : Lt D → ℕ) : List (Lt D) → ℕ
  | [] => 0
  | x :: w => κ x * lin κ s w + s x

theorem lin_append (κ s : Lt D → ℕ) (u w : List (Lt D)) :
    lin κ s (u ++ w) = (u.map κ).prod * lin κ s w + lin κ s u := by
  induction u with
  | nil =>
    show lin κ s w = 1 * lin κ s w + 0
    rw [one_mul, add_zero]
  | cons x u ih =>
    show κ x * lin κ s (u ++ w) + s x = (κ x * (u.map κ).prod) * lin κ s w + (κ x * lin κ s u + s x)
    rw [ih]
    ring

/-- Arithmetic. The four rules of an equation `y = 1 + w` force the equation for the column
sums. -/
theorem succ_of_plus {κ s : Lt D → ℕ} (ho : κ .o = 1) {r : ℕ × List ℕ}
    (h : ∀ ρ ∈ plusRules (D := D) r, lin κ s ρ.2 < lin κ s ρ.1) :
    κ (.v r.1) = 1 + ((r.2.map Lt.v).map κ).prod := by
  have h1 := h _ List.mem_cons_self
  have h2 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h3 := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h4 := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)))
  simp only [lin, lin_append, List.cons_append, List.nil_append, ho, one_mul, mul_zero, zero_add]
    at h1 h2 h3 h4
  generalize ((r.2.map Lt.v).map κ).prod = W at *
  generalize lin κ s (r.2.map Lt.v) = c at *
  generalize κ (.v r.1) = y at *
  generalize s (.v r.1) = z at *
  generalize s .o = g at *
  have e1 : y * (c + g + g + g) = y * c + 3 * (y * g) := by ring
  have e2 : W * (z + g + g + g) = W * z + 3 * (W * g) := by ring
  rw [e1, e2] at h3 h4
  have h5 : (3 * y) * g < (5 + 3 * W) * g := by
    have e3 : (3 * y) * g = 3 * (y * g) := by ring
    have e4 : (5 + 3 * W) * g = 5 * g + 3 * (W * g) := by ring
    omega
  have h6 : (3 + 3 * W) * g < (2 + 3 * y) * g := by
    have e3 : (3 + 3 * W) * g = 3 * g + 3 * (W * g) := by ring
    have e4 : (2 + 3 * y) * g = 2 * g + 3 * (y * g) := by ring
    omega
  have h7 := Nat.lt_of_mul_lt_mul_right h5
  have h8 := Nat.lt_of_mul_lt_mul_right h6
  omega

/-- An interpretation of dimension `D` over the natural numbers that orients the system of a list
of equations gives a solution in positive numbers. No condition of monotonicity is needed. -/
theorem solves_of_orients (hD : 0 < D) {J : Set (Fin D)} {δ : ℕ} (hδ : 0 < δ)
    {I : Interpretation ℕ strSig D}
    (h : ∀ ρ ∈ fixSys D E, I.Orients J δ (strT ρ.1) (strT ρ.2)) :
    ∃ m : ℕ → ℕ, (∀ k, 1 ≤ m k) ∧ Solves m E := by
  have hr : ∀ r ∈ lRules D E, I.Orients J δ (strT (r.1.map cd)) (strT (r.2.map cd)) :=
    fun r hr => h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  have hle : ∀ r ∈ lRules D E, EntryLe (matW (lmat I) (r.2.map cd)) (matW (lmat I) (r.1.map cd)) :=
    fun r h1 => matW_le_of_weak (hr r h1).weak
  have hlt : ∀ r ∈ lRules D E, ∑ i, wvec I (r.2.map cd) i < ∑ i, wvec I (r.1.map cd) i := by
    intro r h1
    obtain ⟨i, _, hi⟩ := (hr r h1 0).2
    rw [eval_strT, eval_strT] at hi
    simp only [Pi.zero_apply, Matrix.mulVec_zero, zero_add] at hi
    exact Finset.sum_lt_sum (fun j _ => wvec_le_of_weak (hr r h1).weak j)
      ⟨i, Finset.mem_univ i, by omega⟩
  -- the letters with bounded growth
  let Γ : List ℕ := cd (.o : Lt D) :: (perms D).map fun σ => cd (.g σ)
  have ho : cd (.o : Lt D) ∈ Γ := List.mem_cons_self
  have hg : ∀ σ : Equiv.Perm (Fin D), cd (.g σ) ∈ Γ := fun σ =>
    List.mem_cons_of_mem _ (List.mem_map.2 ⟨σ, mem_perms σ, rfl⟩)
  have hΓ : ∀ a ∈ Γ, ∃ b : Lt D, cd b = a ∧ ∀ r ∈ tRules b, r ∈ lRules D E := by
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨.o, rfl, fun r h1 => mem_base (mem_to h1)⟩
    · obtain ⟨σ, _, rfl⟩ := List.mem_map.1 ha
      exact ⟨.g σ, rfl, fun r h1 => mem_base (mem_tg h1)⟩
  have hT : ∀ a ∈ Γ, ∀ b ∈ Γ, ∀ c ∈ Γ,
      EntryLe (lmat I b * lmat I c * lmat I 0) (lmat I 0 * lmat I a) := by
    intro a ha b hb c hc
    obtain ⟨a', rfl, ha'⟩ := hΓ a ha
    obtain ⟨b', rfl, hb'⟩ := hΓ b hb
    obtain ⟨c', rfl, hc'⟩ := hΓ c hc
    have h1 : EntryLe (matW (lmat I) [1]) (matW (lmat I) [0, cd a']) :=
      hle _ (ha' _ List.mem_cons_self)
    have h2 : EntryLe (matW (lmat I) [cd b', 2]) (matW (lmat I) [1]) :=
      hle _ (hb' _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h3 : EntryLe (matW (lmat I) [cd c', 0]) (matW (lmat I) [2]) :=
      hle _ (hc' _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [matW_pair, matW_single] at h1 h2 h3
    have h4 := (EntryLe.refl (lmat I (cd b'))).mul h3
    rw [← mul_assoc] at h4
    exact h4.trans (h2.trans h1)
  have hT1 : EntryLe 1 (lmat I 0) := by
    have h1 : EntryLe (matW (lmat I) []) (matW (lmat I) [0]) :=
      hle _ (mem_base (mem_few List.mem_cons_self))
    rwa [matW_nil, matW_single] at h1
  have hdiag : ∀ w : List ℕ, (∀ a ∈ w, a ∈ Γ) → ∀ i, matW (lmat I) w i i ≤ 1 :=
    fun w hw i => diag_le_one (lmat I) (lmat I 0) Γ hT hT1 hw i
  obtain ⟨hMo, f, hf, hinj, htrans⟩ := full_action hdiag ho hg
    (hle _ (mem_base (mem_few (List.mem_cons_of_mem _ List.mem_cons_self))))
    (fun σ τ => hle _ (mem_base (mem_prod (σ := σ) (τ := τ) List.mem_cons_self)))
    (fun σ τ => hle _ (mem_base (mem_prod (σ := σ) (τ := τ)
      (List.mem_cons_of_mem _ List.mem_cons_self))))
    (hle _ (mem_base (mem_few (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))))
    (fun σ hσ hall => not_orients_pq hδ hall (hr _ (mem_base (mem_test (σ := σ) (by
      unfold testRules
      rw [if_neg hσ]
      exact List.mem_singleton.2 rfl)))))
  -- the column sums
  let κ : Lt D → ℕ := fun x => ∑ i, lmat I (cd x) i ⟨0, hD⟩
  let s : Lt D → ℕ := fun x => ∑ i, lvec I (cd x) i
  have hSc : ∀ x : Lt D, (x = .a ∨ x = .c ∨ ∃ k ∈ vars E, x = .v k) →
      (∀ v : Fin D → ℕ, ∑ i, (lmat I (cd x) *ᵥ v) i = κ x * ∑ j, v j) ∧ 1 ≤ κ x := by
    intro x hx
    have hmem : ∀ r ∈ scRules x, r ∈ lRules D E := by
      intro r h1
      refine mem_sc ?_
      rcases hx with rfl | rfl | ⟨k, hk, rfl⟩
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_append_left _ h1)
      · exact mem_scv hk h1
    have hcomm : ∀ σ : Equiv.Perm (Fin D),
        lmat I (cd x) * lmat I (cd (.g σ)) = lmat I (cd (.g σ)) * lmat I (cd x) := by
      intro σ
      have h1 : EntryLe (matW (lmat I) [cd (.g σ), cd x])
          (matW (lmat I) [cd (.o : Lt D), cd x, cd (.g σ)]) :=
        hle _ (hmem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2
          ⟨σ, mem_perms σ, List.mem_cons_self⟩)))
      have h2 : EntryLe (matW (lmat I) [cd x, cd (.g σ)])
          (matW (lmat I) [cd (.o : Lt D), cd (.g σ), cd x]) :=
        hle _ (hmem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2
          ⟨σ, mem_perms σ, List.mem_cons_of_mem _ List.mem_cons_self⟩)))
      rw [matW_cons _ (cd (.o : Lt D)), hMo, one_mul, matW_pair, matW_pair] at h1 h2
      exact EntryLe.antisymm h2 h1
    refine ⟨fun v => sum_mulVec_of_col (fun j =>
      col_const (P := fun σ : Equiv.Perm (Fin D) => lmat I (cd (.g σ))) hf hinj htrans hcomm j
        ⟨0, hD⟩) v, ?_⟩
    have h1 : EntryLe (matW (lmat I) []) (matW (lmat I) [cd (.o : Lt D), cd x]) :=
      hle _ (hmem _ List.mem_cons_self)
    rw [matW_pair, hMo, one_mul, matW_nil] at h1
    have h2 := h1 ⟨0, hD⟩ ⟨0, hD⟩
    rw [Matrix.one_apply_eq] at h2
    exact h2.trans (Finset.single_le_sum (f := fun i => lmat I (cd x) i ⟨0, hD⟩)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  have hone : ∑ i, (1 : Matrix (Fin D) (Fin D) ℕ) i ⟨0, hD⟩ = 1 := by
    rw [Finset.sum_eq_single (⟨0, hD⟩ : Fin D)]
    · exact Matrix.one_apply_eq _
    · intro i _ hi
      exact Matrix.one_apply_ne hi
    · intro h1
      exact absurd (Finset.mem_univ _) h1
  have hκo : κ .o = 1 := by
    show ∑ i, lmat I (cd (.o : Lt D)) i ⟨0, hD⟩ = 1
    rw [hMo, hone]
  have hSco : ∀ v : Fin D → ℕ, ∑ i, (lmat I (cd (.o : Lt D)) *ᵥ v) i = κ .o * ∑ j, v j := by
    intro v
    rw [hκo, hMo, Matrix.one_mulVec, one_mul]
  -- the letter `e` has the identity matrix
  have hMe : lmat I (cd (.e : Lt D)) = 1 := by
    have h1 : EntryLe (matW (lmat I) []) (matW (lmat I) [cd (.e : Lt D)]) :=
      hle _ (mem_base (mem_few (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    rw [matW_nil, matW_single] at h1
    have h2 : EntryLe (matW (lmat I) [cd (.c : Lt D), cd (.a : Lt D), cd (.e : Lt D)])
        (matW (lmat I) [cd (.a : Lt D), cd (.c : Lt D)]) :=
      hle _ (mem_base (mem_few (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))))
    obtain ⟨ha1, ha2⟩ := hSc .a (Or.inl rfl)
    obtain ⟨hc1, hc2⟩ := hSc .c (Or.inr (Or.inl rfl))
    have h3 : ∑ i, (matW (lmat I) [cd (.c : Lt D), cd (.a : Lt D), cd (.e : Lt D)] *ᵥ fun _ => 1) i ≤
        ∑ i, (matW (lmat I) [cd (.a : Lt D), cd (.c : Lt D)] *ᵥ fun _ => 1) i := sum_one_mono h2
    rw [matW_cons, matW_pair, matW_pair, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hc1, ha1, ha1, hc1, mul_left_comm] at h3
    have h4 : ∑ i, (lmat I (cd (.e : Lt D)) *ᵥ fun _ => 1) i ≤ ∑ _i : Fin D, 1 :=
      Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h3 ha2) hc2
    have hd : ∀ i, 1 ≤ lmat I (cd (.e : Lt D)) i i := fun i => by
      have h5 := h1 i i
      rwa [Matrix.one_apply_eq] at h5
    have h5 : ∀ i, 1 ≤ (lmat I (cd (.e : Lt D)) *ᵥ fun _ => 1) i := fun i =>
      ((hd i).trans (le_of_eq (mul_one _).symm)).trans
        (Finset.single_le_sum (f := fun j => lmat I (cd (.e : Lt D)) i j * 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    have h6 := (Finset.sum_eq_sum_iff_of_le fun i _ => h5 i).1
      (le_antisymm (Finset.sum_le_sum fun i _ => h5 i) h4)
    ext i j
    have h7 : 1 = ∑ j, lmat I (cd (.e : Lt D)) i j * 1 := h6 i (Finset.mem_univ i)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h7
    have h8 := hd i
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq]
      omega
    · rw [Matrix.one_apply_ne hij]
      have h9 : ∑ j ∈ Finset.univ.erase i, lmat I (cd (.e : Lt D)) i j * 1 = 0 := by omega
      have h10 := (Finset.sum_eq_zero_iff.1 h9) j
        (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)
      rwa [mul_one] at h10
  -- words of letters with one column sum
  have hprod : ∀ w : List (Lt D),
      (∀ x ∈ w, ∀ v : Fin D → ℕ, ∑ i, (lmat I (cd x) *ᵥ v) i = κ x * ∑ j, v j) →
      ∀ v : Fin D → ℕ, ∑ i, (matW (lmat I) (w.map cd) *ᵥ v) i = (w.map κ).prod * ∑ j, v j := by
    intro w
    induction w with
    | nil =>
      intro _ v
      show ∑ i, ((1 : Matrix (Fin D) (Fin D) ℕ) *ᵥ v) i = 1 * _
      rw [Matrix.one_mulVec, one_mul]
    | cons x w ih =>
      intro hw v
      rw [List.map_cons, matW_cons, ← Matrix.mulVec_mulVec, hw x List.mem_cons_self,
        ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)), List.map_cons, List.prod_cons, mul_assoc]
  have hlin : ∀ w : List (Lt D),
      (∀ x ∈ w, ∀ v : Fin D → ℕ, ∑ i, (lmat I (cd x) *ᵥ v) i = κ x * ∑ j, v j) →
      ∑ i, wvec I (w.map cd) i = lin κ s w := by
    intro w
    induction w with
    | nil =>
      intro _
      exact Finset.sum_eq_zero fun _ _ => rfl
    | cons x w ih =>
      intro hw
      show ∑ i, ((lmat I (cd x) *ᵥ wvec I (w.map cd)) i + lvec I (cd x) i) = κ x * lin κ s w + s x
      rw [Finset.sum_add_distrib, hw x List.mem_cons_self,
        ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))]
  have hvw : ∀ w : List ℕ, (∀ k ∈ w, k ∈ vars E) → ∀ x ∈ w.map (Lt.v (D := D)), ∀ v : Fin D → ℕ,
      ∑ i, (lmat I (cd x) *ᵥ v) i = κ x * ∑ j, v j := by
    intro w hw x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact (hSc _ (Or.inr (Or.inr ⟨k, hw k hk, rfl⟩))).1
  have hmap : ∀ w : List ℕ, (∀ k ∈ w, k ∈ vars E) →
      (w.map fun k => max 1 (κ (.v k))).prod = ((w.map Lt.v).map κ).prod := by
    intro w hw
    rw [List.map_map]
    refine congrArg List.prod (List.map_congr_left fun k hk => ?_)
    exact max_eq_right (hSc _ (Or.inr (Or.inr ⟨k, hw k hk, rfl⟩))).2
  refine ⟨fun k => max 1 (κ (.v k)), fun k => le_max_left _ _, fun r h1 => ?_, fun r h1 => ?_⟩
  · have hv1 : r.1 ∈ vars E :=
      List.mem_append_left _ (List.mem_flatMap.2 ⟨r, h1, List.mem_cons_self⟩)
    have hv2 : ∀ k ∈ r.2, k ∈ vars E := fun k hk =>
      List.mem_append_left _ (List.mem_flatMap.2 ⟨r, h1, List.mem_cons_of_mem _ hk⟩)
    show max 1 (κ (.v r.1)) = 1 + (r.2.map fun k => max 1 (κ (.v k))).prod
    rw [hmap r.2 hv2, max_eq_right (hSc _ (Or.inr (Or.inr ⟨r.1, hv1, rfl⟩))).2]
    refine succ_of_plus (s := s) hκo fun ρ hρ => ?_
    have h2 := hlt ρ (mem_plus h1 hρ)
    have hy := (hSc _ (Or.inr (Or.inr ⟨r.1, hv1, rfl⟩))).1
    have hall : ∀ x : Lt D, (x = .o ∨ x = .v r.1 ∨ x ∈ r.2.map Lt.v) → ∀ v : Fin D → ℕ,
        ∑ i, (lmat I (cd x) *ᵥ v) i = κ x * ∑ j, v j := by
      rintro x (rfl | rfl | hx)
      · exact hSco
      · exact hy
      · exact hvw r.2 hv2 x hx
    have hw : (∀ x ∈ ρ.1, x = .o ∨ x = .v r.1 ∨ x ∈ r.2.map Lt.v) ∧
        ∀ x ∈ ρ.2, x = .o ∨ x = .v r.1 ∨ x ∈ r.2.map Lt.v := by
      simp only [plusRules, List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl | rfl | rfl <;> constructor <;> intro x hx <;>
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx <;> tauto
    rwa [hlin _ fun x hx => hall x (hw.1 x hx), hlin _ fun x hx => hall x (hw.2 x hx)] at h2
  · have hv1 : ∀ k ∈ r.1, k ∈ vars E := fun k hk =>
      List.mem_append_right _ (List.mem_flatMap.2 ⟨r, h1, List.mem_append_left _ hk⟩)
    have hv2 : ∀ k ∈ r.2, k ∈ vars E := fun k hk =>
      List.mem_append_right _ (List.mem_flatMap.2 ⟨r, h1, List.mem_append_right _ hk⟩)
    rw [hmap r.1 hv1, hmap r.2 hv2]
    have key : ∀ u w : List ℕ, (∀ k ∈ u, k ∈ vars E) → (∀ k ∈ w, k ∈ vars E) →
        ((.e :: u.map .v, w.map .v) : Rl D) ∈ lRules D E →
          ((w.map Lt.v).map κ).prod ≤ ((u.map Lt.v).map κ).prod := by
      intro u w hu hw hm
      have h2 : EntryLe (matW (lmat I) ((w.map Lt.v).map cd))
          (matW (lmat I) (cd (.e : Lt D) :: (u.map Lt.v).map cd)) := hle _ hm
      rw [matW_cons, hMe, one_mul] at h2
      have h3 : ∑ i, (matW (lmat I) ((w.map (Lt.v (D := D))).map cd) *ᵥ fun _ => 1) i ≤
          ∑ i, (matW (lmat I) ((u.map (Lt.v (D := D))).map cd) *ᵥ fun _ => 1) i := sum_one_mono h2
      rw [hprod _ (hvw w hw), hprod _ (hvw u hu)] at h3
      refine Nat.le_of_mul_le_mul_right h3 ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      exact hD
    exact le_antisymm
      (key r.2 r.1 hv2 hv1 (mem_mono h1 (List.mem_cons_of_mem _ List.mem_cons_self)))
      (key r.1 r.2 hv1 hv2 (mem_mono h1 List.mem_cons_self))

/-- **The equivalence for a fixed dimension.** The string system of the equations for the dimension
`d + 1` is oriented by an interpretation of this dimension over the natural numbers if and only if the
equations have a solution in positive natural numbers. -/
theorem fixSys_iff (d : ℕ) (E : Eqs) :
    ((∃ (J : Set (Fin (d + 1))) (δ : ℕ), 0 < δ ∧ ∃ I : Interpretation ℕ strSig (d + 1),
      ∀ ρ ∈ fixSys (d + 1) E, I.Orients J δ (strT ρ.1) (strT ρ.2)) ↔
        ∃ m : ℕ → ℕ, (∀ k, 1 ≤ m k) ∧ Solves m E) ∧
    ((∃ I : Interpretation ℕ strSig (d + 1), I.IsMonotone Set.univ ∧
      ∀ J : Set (Fin (d + 1)), J.Nonempty → ∀ ρ ∈ fixSys (d + 1) E,
        I.Orients J 1 (strT ρ.1) (strT ρ.2)) ↔ ∃ m : ℕ → ℕ, (∀ k, 1 ≤ m k) ∧ Solves m E) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨J, δ, hδ, I, h⟩
    exact solves_of_orients (Nat.succ_pos d) hδ h
  · rintro ⟨m, hm, h⟩
    obtain ⟨I, _, h1⟩ := orients_of_solves (d := d) hm h
    exact ⟨Set.univ, 1, one_pos, I, h1 _ ⟨0, Set.mem_univ 0⟩⟩
  · rintro ⟨I, _, h⟩
    exact solves_of_orients (Nat.succ_pos d) one_pos (h Set.univ ⟨0, Set.mem_univ 0⟩)
  · rintro ⟨m, hm, h⟩
    exact orients_of_solves hm h

end Forward

end ObservationBoundary.Meta.MatrixTermination
