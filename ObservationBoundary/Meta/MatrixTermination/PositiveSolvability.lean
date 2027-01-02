/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.DPRM.Acceptance
import ObservationBoundary.Meta.MatrixTermination.DPRM.Code
import ObservationBoundary.Meta.MatrixTermination.PositiveEncoding

set_option autoImplicit false

/-!
# From halting to the positive equation in Problem 28

The program compiler and the polynomial description of accepting runs are due
to Cameron Freer. This file specializes their common graph to an input power.
The input power is positive even at zero. The equation is fixed before the
varying natural input is supplied.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Problem28

open Nat.Partrec (Code)
open Hilbert10 (ExpTerm ExpDioph)
open Hilbert10.RegisterMachine (exists_machine_graph expDioph_accepts_regs Accepts)

/-- Any enumerable set has one positive equation with the two designated coordinates. -/
theorem enumerable_equation {R : ℕ → Prop} (h : REPred R) : ∃ p, Represents R p := by
  have hf : Partrec fun n : ℕ => (Part.assert (R n) fun _ => Part.some ()).map
      (fun _ => (0 : ℕ)) := h.map (Computable.const (0 : ℕ)).to₂
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  obtain ⟨k,P,hP⟩ := exists_machine_graph c
  have em (n : ℕ) : (∃ y, Accepts P n y) ↔ R n := by
    simp only [hP, ← Part.dom_iff_mem, hc]
    simp [Part.assert]
  let t : ExpTerm (Unit ⊕ Bool) := .var (.inl ())
  let x : ExpTerm (Unit ⊕ Bool) := .var (.inr false)
  let y : ExpTerm (Unit ⊕ Bool) := .var (.inr true)
  have de := (ExpDioph.of_eq (s := t) (t := .pow (.const 2) x)).and
    (expDioph_accepts_regs P x y)
  apply positive_equation
  apply de.ex.dioph.ext
  intro v
  change (∃ w : Bool → ℕ, v () = 2 ^ (w false) ∧ Accepts P (w false) (w true)) ↔
    ∃ n, v () = 2^n ∧ R n
  constructor
  · rintro ⟨w,hw,ha⟩
    exact ⟨w false,hw,(em _).mp ⟨w true,ha⟩⟩
  · rintro ⟨n,hn,hr⟩
    obtain ⟨z,hz⟩ := (em n).mpr hr
    exact ⟨fun b => if b then z else n, hn, hz⟩

/-- The program with the indicated code halts on input zero. -/
def Halts (n : ℕ) : Prop := ((Denumerable.ofNat Code n).eval 0).Dom

theorem halts_enumerable : REPred Halts := by
  have h : Partrec fun c : Code => Part.assert (c.eval 0).Dom fun _ => Part.some () :=
    ComputablePred.halting_problem_re 0
  exact h.comp (Computable.ofNat Code)

theorem halts_undecidable : ¬ ComputablePred Halts := by
  intro h
  obtain ⟨f,hf,he⟩ := ComputablePred.computable_iff.mp h
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun c : Code => f (Encodable.encode c), hf.comp Computable.encode, ?_⟩
  funext c
  simpa only [Halts, Denumerable.ofNat_encode] using congrFun he (Encodable.encode c)

/-- Only existence of a fixed polynomial is needed. Its input specialization is primitive recursive. -/
theorem enumerable_reduces {R : ℕ → Prop} (h : REPred R) : R ≤₀ SolvablePos ℕ := by
  obtain ⟨p,hp⟩ := enumerable_equation h
  exact ⟨specialize p, (specialize_primrec p).to_comp, represents_iff hp⟩

/-- The former arithmetic premise, now a conclusion of the halting theorem. -/
theorem positive_undecidable : ¬ ComputablePred (SolvablePos ℕ) :=
  fun h => halts_undecidable (ComputablePred.computable_of_manyOneReducible
    (enumerable_reduces halts_enumerable) h)

end ObservationBoundary.Meta.MatrixTermination.Problem28
