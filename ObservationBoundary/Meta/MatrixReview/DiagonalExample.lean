import ObservationBoundary.Meta.MatrixReview.LocalAlgebra

set_option autoImplicit false

/-!
# The diagonal example of RTA 107 in any arity

A term carries a root label and the number of internal nodes at which all
child labels agree. The rule preserves its root and removes at least one mark.
No derivation height occurs in this algebra.
-/

namespace ObservationBoundary.Meta.MatrixReview.Diagonal

open ObservationBoundary.Meta.MatrixTermination
open ObservationBoundary.Meta.MatrixReview.FirstOrder

variable {C X : Type} {k : ℕ}

def ar (k : ℕ) (s : Option C) : ℕ := s.elim k (fun _ => 0)
def signature (C : Type) (k : ℕ) : Signature := ⟨Option C,ar k⟩
abbrev Point (C : Type) := Option C × ℕ
abbrev Tree (k : ℕ) (C X : Type) := Term (signature C k) X

def diag (k : ℕ) (x : X) : Tree k C X := .app none fun _ => .var x
def symbol (k : ℕ) (c : C) : Tree k C X := .app (some c) fun i => Fin.elim0 i
def mixed (cs : Fin k → C) : Tree k C X := .app none fun i => symbol k (cs i)

def system (x : X) (cs : Fin k → C) : TRS (signature C k) X :=
  fun l r => l = diag k x ∧ r = mixed cs

noncomputable def extra (s : Option C) {n : ℕ} (f : Fin n → Option C) : ℕ := by
  classical
  exact if s = none ∧ (∀ i j, f i = f j) then 1 else 0

noncomputable def op (k : ℕ) (s : Option C) (ts : Fin (ar k s) → Point C) : Point C :=
  (s,(∑ i, (ts i).2) + extra s (fun i => (ts i).1))

noncomputable def alg (C : Type) (k : ℕ) : Algebra (signature C k) where
  A := Point C
  op := op k
  gt a b := a.1 = b.1 ∧ b.2 < a.2
  trans h g := ⟨h.1.trans g.1,lt_trans g.2 h.2⟩
  mono s ts i a b h := by
    change Option C at s
    change Point C at a b
    change a.1 = b.1 ∧ b.2 < a.2 at h
    change Fin (ar k s) → Point C at ts
    have e : (fun j => (Function.update ts i a j).1) = fun j => (Function.update ts i b j).1 := by
      funext j
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using h.1
      · simp [Function.update_of_ne hj]
    refine ⟨rfl,?_⟩
    simp only [op,e]
    apply Nat.add_lt_add_right
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
    · by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using h.2.le
      · simp [Function.update_of_ne hj]
    · simpa only [Function.update_self] using h.2

theorem finite_marks (k : ℕ) (C X : Type) : Nonempty (Incidence (alg C k) X 1) := by
  let size : (alg C k).A → ℕ := fun a => (show Point C from a).2
  refine ⟨{
    color := Unit
    place := fun a => Fin (size a)
    mark := fun a => Fin (size a)
    η := fun _ => (none,0)
    leaf := fun _ => Function.Embedding.nonempty_of_card_le ?_
    localOp := fun s ts => Function.Embedding.nonempty_of_card_le ?_
    label := fun a => Function.Embedding.nonempty_of_card_le ?_
    loss := fun a b h => Function.Embedding.nonempty_of_card_le ?_
  }⟩
  · simp [size]
  · simp only [Fintype.card_fin,Fintype.card_option,Fintype.card_sigma]
    change (∑ i, size (ts i)) + extra (C := C) s (fun i => (show Point C from ts i).1) ≤
      (∑ i, size (ts i)) + 1
    apply Nat.add_le_add_left
    unfold extra
    split <;> decide
  · simp
  · simp only [Fintype.card_option,Fintype.card_fin]
    exact h.2

theorem accepted (x : X) (cs : Fin k → C) (hne : ∃ i j, cs i ≠ cs j) :
    (alg C k).Accepts (system x cs) := by
  classical
  rintro _ _ ⟨rfl,rfl⟩ η
  change X → Point C at η
  have hc (z : C) : (alg C k).eval η (symbol k z) = (some z,0) := by
    change op k (some z) _ = _
    simp [op,extra,ar]
  have h0 : ¬ ∀ i j, cs i = cs j := by
    obtain ⟨i,j,hij⟩ := hne
    exact fun h => hij (h i j)
  refine ⟨rfl,?_⟩
  change (op k (none : Option C) (fun i => (alg C k).eval η (symbol k (cs i)))).2 <
    (op k (none : Option C) (fun _ => η x)).2
  simp only [hc,op,extra]
  simp [ar,h0]

theorem linear (x : X) (cs : Fin k → C) (hne : ∃ i j, cs i ≠ cs j) :
    Degree (system x cs) 1 := by
  obtain ⟨cert⟩ := finite_marks k C X
  exact cert.sound (accepted x cs hne)

/-- The input zero at every variable makes any nonnegative affine interpretation fail. -/
theorem no_matrix (x : X) (cs : Fin k → C) {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] {D : ℕ}
    (I : Interpretation R (signature C k) D) (J : Set (Fin D)) {δ : R} (hδ : 0 < δ) :
    ¬ I.Orients J δ (diag k x) (mixed cs) := by
  intro h
  obtain ⟨i,_,hi⟩ := (h 0).2
  have z : I.eval 0 (diag k x) = I.const none := by
    simp [diag,Interpretation.eval,Interpretation.apply]
  have low : I.const none i ≤ I.eval 0 (mixed (X := X) cs) i := by
    simp only [mixed,Interpretation.eval,Interpretation.apply,Pi.add_apply]
    exact le_add_self
  rw [z] at hi
  exact (not_lt_of_ge (hi.trans low)) (lt_add_of_pos_right _ hδ)

end ObservationBoundary.Meta.MatrixReview.Diagonal
