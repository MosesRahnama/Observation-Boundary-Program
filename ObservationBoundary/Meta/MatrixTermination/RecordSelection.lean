/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.PositiveSolvability

set_option autoImplicit false

/-!
# No uniform algorithm selects an unbounded binary record

An observer is supplied by an ordinary program index. The
promise even includes a primitive recursive function computing the same colors.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Problem28

open Nat.Partrec (Code)

def BinaryProgram (c : Code) : Prop :=
  ∃ f : ℕ → ℕ, Primrec f ∧ ∀ n, f n ≤ 1 ∧ c.eval n = Part.some (f n)

/-- A selector is required to halt only on the promised indices. -/
theorem no_uniform_selection :
    ¬ ∃ s : ℕ →. ℕ, Partrec s ∧ ∀ c : Code, BinaryProgram c →
      ∃ b, b ∈ s (Encodable.encode c) ∧ ∀ B, ∃ n ≥ B, b ∈ c.eval n := by
  rintro ⟨s,hs,h⟩
  obtain ⟨k,hk⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hs)
  let answer (p : Code × ℕ) := (Code.evaln p.2 k (Encodable.encode p.1)).getD 0
  have ha : Primrec answer :=
    Primrec.option_getD.comp (Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair Primrec.snd (Primrec.const k))
        (Primrec.encode.comp Primrec.fst))) (Primrec.const 0)
  let d (p : Code × ℕ) : ℕ := if answer p = 0 then 1 else 0
  have hd : Primrec d := Primrec.ite (Primrec.eq.comp ha (Primrec.const 0))
    (Primrec.const 1) (Primrec.const 0)
  obtain ⟨c,hc⟩ := Code.fixed_point₂ (f := fun c n => Part.some (d (c,n))) hd.to_comp.partrec.to₂
  have hb : BinaryProgram c := by
    refine ⟨fun n => d (c,n), hd.comp (Primrec.pair (Primrec.const c) Primrec.id), fun n => ?_⟩
    rw [hc]
    refine ⟨?_,rfl⟩
    change (if answer (c,n) = 0 then 1 else 0 : ℕ) ≤ 1
    split <;> decide
  obtain ⟨b,hsb,hb'⟩ := h c hb
  rw [← hk] at hsb
  obtain ⟨B,hB⟩ := Code.evaln_complete.mp hsb
  obtain ⟨n,hn,hn'⟩ := hb' B
  have eq : Code.evaln n k (Encodable.encode c) = some b := Code.evaln_mono hn hB
  have hne : b ≠ d (c,n) := by
    simp only [d,answer,eq,Option.getD_some]
    split <;> omega
  rw [hc] at hn'
  exact hne (Part.mem_some_iff.mp hn')

end ObservationBoundary.Meta.MatrixTermination.Problem28
