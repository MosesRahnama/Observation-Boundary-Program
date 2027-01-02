/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.FixedAlphabet28
import ObservationBoundary.Meta.BoundaryObserver.MergedPair

set_option autoImplicit false

/-!
# A finite computable observation has one record containing a halting reduction

The observation may inspect the syntax of its
input. No invariance under equality of partial functions is assumed.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Problem28

open Nat.Partrec (Code)
open ObservationBoundary.Meta.BoundaryObserver.MergedPair

/-- A total search with a computable test and a witness for each input. -/
theorem search_total (p : ℕ → ℕ → Bool) (hp : Computable₂ p) (h : ∀ n, ∃ m, p n m = true) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, p n (g n) = true := by
  have hp' : Partrec₂ (fun n m => Part.some (p n m)) := hp.partrec₂
  have hc := Partrec.rfind hp'
  have dom : ∀ n, ∃ m, m ∈ Nat.rfind (fun j => Part.some (p n j)) := by
    intro n
    obtain ⟨m,hm⟩ := h n
    obtain ⟨i,hi,_⟩ := Nat.rfind_min' (p := p n) hm
    exact ⟨i,hi⟩
  choose g hg using dom
  refine ⟨g, ?_, fun n => ?_⟩
  · change Partrec (fun n => Part.some (g n))
    exact hc.of_eq (fun n => Part.eq_some_iff.mpr (hg n))
  · simpa using (Nat.rfind_spec (hg n))

/-- The selected index inspects the color of the actual specialized program. -/
theorem code_switch (test : ℕ → Bool) (ht : Computable test) :
    ∃ d : ℕ → ℕ → ℕ, Computable₂ d ∧ ∀ x y,
      (test (d x y) = true → (Halts (d x y) ↔ Halts x)) ∧
      (test (d x y) ≠ true → (Halts (d x y) ↔ Halts y)) := by
  let run (n : ℕ) := (Denumerable.ofNat Code n).eval 0
  have hr : Partrec run := Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0)
  let tag (c : Code) (n : ℕ) := Encodable.encode (Code.curry c n)
  have tagc : Computable₂ tag := Computable.encode.comp₂ Code.primrec₂_curry.to_comp
  let first (p : Code × ℕ) := p.2.unpair.1
  have hu : Computable first := Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hb : Computable (fun p : Code × ℕ => test (tag p.1 (first p))) :=
    ht.comp (tagc.comp Computable.fst hu)
  let F (c : Code) (i : ℕ) : Part ℕ :=
    cond (test (tag c i.unpair.1)) (run i.unpair.1.unpair.1) (run i.unpair.1.unpair.2)
  have hF : Partrec₂ F := Partrec.cond hb
    (hr.comp (Computable.fst.comp (Computable.unpair.comp hu)))
    (hr.comp (Computable.snd.comp (Computable.unpair.comp hu)))
  obtain ⟨c, hc⟩ := Code.fixed_point₂ hF
  let d (x y : ℕ) := tag c (Nat.pair x y)
  have hd : Computable₂ d := (tagc.comp (Computable.const c) Primrec₂.natPair.to_comp).to₂
  refine ⟨d, hd, fun x y => ?_⟩
  have eq : (Denumerable.ofNat Code (d x y)).eval 0 =
      cond (test (d x y)) (run x) (run y) := by
    unfold d
    change (Denumerable.ofNat Code (Encodable.encode (Code.curry c (Nat.pair x y)))).eval 0 = _
    rw [Denumerable.ofNat_encode, Code.eval_curry, hc]
    simp only [F, Nat.unpair_pair]
  constructor
  · intro h
    unfold Halts
    rw [eq,h]
    rfl
  · intro h
    unfold Halts
    rw [eq, Bool.eq_false_iff.mpr h]
    rfl

/-- For any finite computable coloring one color retains the halting problem.
The proof chooses that color existentially. The reduction for the chosen color is computable. -/
theorem hard_color {Y : Type} [Primcodable Y] (s : Finset Y) (c : ℕ → Y) (hc : Computable c)
    (hs : ∀ n, c n ∈ s) :
    ∃ (y : Y) (g : ℕ → ℕ), Computable g ∧ ∀ n, c (g n) = y ∧ (Halts (g n) ↔ Halts n) := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => exact (Finset.notMem_empty _ (hs 0)).elim
  | @insert a s _ ih =>
    let test : ℕ → Bool := fun n => decide (c n = a)
    have ht : Computable test :=
      (show Primrec (fun y : Y => decide (y = a)) from
        Primrec.eq.comp Primrec.id (Primrec.const a)).to_comp.comp hc
    obtain ⟨d,hd,hswitch⟩ := code_switch test ht
    by_cases h : ∀ x, ∃ t, test (d x t) = true
    · obtain ⟨g,hg,hgood⟩ := search_total _ (ht.comp₂ hd) h
      exact ⟨a, fun n => d n (g n), hd.comp Computable.id hg, fun n =>
        ⟨of_decide_eq_true (hgood n), (hswitch n _).1 (hgood n)⟩⟩
    obtain ⟨x,hx⟩ := not_forall.mp h
    have miss : ∀ t, test (d x t) ≠ true := fun t ht' => hx ⟨t,ht'⟩
    have hd' : Computable (d x) := hd.comp (Computable.const x) Computable.id
    obtain ⟨y,g,hg,hy⟩ := ih (fun t => c (d x t)) (hc.comp hd') (by
      intro t
      exact (Finset.mem_insert.mp (hs _)).resolve_left fun e => miss t (decide_eq_true e))
    exact ⟨y, fun n => d x (g n), hd'.comp hg, fun n =>
      ⟨(hy n).1, ((hswitch x _).2 (miss _)).trans (hy n).2⟩⟩

/-- Opposite labels have explicit witnesses. No undecidability premise is needed here. -/
theorem halts_both : ∃ i j, Halts i ∧ ¬ Halts j := by
  obtain ⟨z,hz⟩ := Code.exists_code.mp Nat.Partrec.zero
  obtain ⟨d,hd⟩ := Code.exists_code.mp Nat.Partrec.none
  refine ⟨Encodable.encode z, Encodable.encode d, ?_, ?_⟩
  · unfold Halts
    rw [Denumerable.ofNat_encode, hz]
    trivial
  · unfold Halts
    rw [Denumerable.ofNat_encode, hd]
    exact fun h => h

/-- Finite exclusions are harmless even after the record has been selected. -/
theorem avoid_finite (F : List Rules) (u : ℕ → Rules) (hu : Computable u)
    {P : Rules → Prop} (he : ∀ n, P (u n) ↔ Halts n) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, u (g n) ∉ F ∧ (Halts (g n) ↔ Halts n) := by
  induction F with
  | nil => exact ⟨id, Computable.id, fun _ => ⟨List.not_mem_nil, Iff.rfl⟩⟩
  | cons a F ih =>
    obtain ⟨g,hg,hm⟩ := ih
    let eqA : Rules → Bool := fun x => decide (x = a)
    have hA : Primrec eqA := Primrec.eq.comp Primrec.id (Primrec.const a)
    obtain ⟨b,k,hk,hc⟩ := hard_color Finset.univ (fun n => eqA (u (g n)))
      (hA.to_comp.comp (hu.comp hg)) (fun _ => Finset.mem_univ _)
    have truth (n : ℕ) : Halts (g (k n)) ↔ Halts n := ((hm _).2.trans (hc n).2)
    have hn : b ≠ true := by
      intro hb
      have eq (n : ℕ) : u (g (k n)) = a := of_decide_eq_true ((hc n).1.trans hb)
      obtain ⟨i,j,hi,hj⟩ := halts_both
      have pi : P (u (g (k i))) := (he _).mpr ((truth i).mpr hi)
      rw [eq i, ← eq j] at pi
      exact hj ((truth j).mp ((he _).mp pi))
    refine ⟨fun n => g (k n), hg.comp hk, fun n => ⟨?_, truth n⟩⟩
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact hn ((hc n).1.symm.trans (decide_eq_true h))
    · exact (hm _).1 h

/-- One record contains copies of the full halting predicate beyond every
finite list. The observation is required to be computable only along the family. -/
theorem hard_record {Y : Type} [Primcodable Y] {u : ℕ → Rules} (hu : Computable u)
    {P : Rules → Prop} (he : ∀ n, P (u n) ↔ Halts n)
    (q : Rules → Y) (hq : Computable (fun n => q (u n))) (s : Finset Y)
    (hs : ∀ n, q (u n) ∈ s) :
    ∃ y ∈ s, ∀ F : List Rules, ∃ g : ℕ → ℕ, Computable g ∧
      ∀ n, u (g n) ∉ F ∧ q (u (g n)) = y ∧ (P (u (g n)) ↔ Halts n) := by
  obtain ⟨y,k,hk,hk'⟩ := hard_color s _ hq hs
  refine ⟨y, (hk' 0).1 ▸ hs (k 0), fun F => ?_⟩
  obtain ⟨g,hg,havoid⟩ := avoid_finite F (fun n => u (k n)) (hu.comp hk) (P := P)
    (fun n => (he _).trans (hk' n).2)
  exact ⟨fun n => k (g n), hk.comp hg, fun n =>
    ⟨(havoid n).1,(hk' _).1,(he _).trans ((hk' _).2.trans (havoid n).2)⟩⟩

/-- The same alphabet works for all computable observations with finite output. -/
theorem rta28_record :
    ∃ A : List ℕ, ∀ (Y : Type) [Primcodable Y] [Finite Y] (q : Rules → Y), Computable q →
      ∃ y, ∀ F : List Rules, ∃ v : ℕ → Rules, Computable v ∧
        ∀ n, ProperPair (v n) ∧ Over A (v n) ∧ StrTerminates (v n) ∧ v n ∉ F ∧
          q (v n) = y ∧ (ExpOriented (v n) ↔ Halts n) := by
  classical
  obtain ⟨A,u,hu,hp,he⟩ := every_enumerable halts_enumerable
  have hn : ∀ n, u n ≠ [] := by
    intro n
    obtain ⟨_,_,_,_,h,_⟩ := (hp n).1
    rw [h]
    exact List.cons_ne_nil _ _
  refine ⟨A, ?_⟩
  intro Y _ hfin q hq
  letI := Fintype.ofFinite Y
  obtain ⟨y,_,hy⟩ := hard_record hu.to_comp (fun n =>
    (he ExpOriented (exponential_between hn) n).symm) q (hq.comp hu.to_comp)
      Finset.univ (fun _ => Finset.mem_univ _)
  refine ⟨y, fun F => ?_⟩
  obtain ⟨g,hg,hm⟩ := hy F
  exact ⟨fun n => u (g n), hu.to_comp.comp hg, fun n =>
    ⟨(hp _).1,(hp _).2.1,(hp _).2.2,hm n⟩⟩

/-- A finite record and an arbitrary set of accepting records cannot classify
the constructed family. The observer needs to halt only on that family. -/
theorem finite_record_obstruction :
    ∃ (A : List ℕ) (u : ℕ → Rules), Primrec u ∧
      (∀ n, ProperPair (u n) ∧ Over A (u n) ∧ StrTerminates (u n)) ∧
      ∀ X : Rules → Prop, Between u X →
        ∀ (Y : Type) [Primcodable Y] [Finite Y],
          ¬ ∃ (q : Rules →. Y) (yes : Y → Prop), Partrec q ∧
            ∀ n, ∃ y, y ∈ q (u n) ∧ (yes y ↔ X (u n)) := by
  classical
  obtain ⟨A,u,hu,hp,he⟩ := every_enumerable halts_enumerable
  refine ⟨A,u,hu,hp,?_⟩
  intro X hX Y _ _
  letI := Fintype.ofFinite Y
  rintro ⟨q,yes,hq,h⟩
  choose g hg hgX using h
  have cg : Computable g := by
    change Partrec (fun n => Part.some (g n))
    exact (hq.comp hu.to_comp).of_eq fun n => Part.eq_some_iff.mpr (hg n)
  obtain ⟨y,k,_,hk⟩ := hard_color Finset.univ g cg (fun _ => Finset.mem_univ _)
  have same (n : ℕ) : yes y ↔ Halts n := by
    rw [← (hk n).1]
    exact (hgX _).trans ((he X hX _).symm.trans (hk n).2)
  obtain ⟨i,j,hi,hj⟩ := halts_both
  exact hj ((same j).mp ((same i).mpr hi))

/-- The Boolean instance recovers Problem 28 through the observation theorem. -/
theorem rta28_by_observation :
    ∃ A : List ℕ, ¬ ∃ f : Rules →. Bool, Partrec f ∧
      ∀ rs, ProperPair rs → Over A rs → StrTerminates rs →
        ∃ b, b ∈ f rs ∧ (b = true ↔ ExpOriented rs) := by
  obtain ⟨A,u,_,hp,he⟩ := finite_record_obstruction
  have hn : ∀ n, u n ≠ [] := by
    intro n
    obtain ⟨_,_,_,_,h,_⟩ := (hp n).1
    rw [h]
    exact List.cons_ne_nil _ _
  refine ⟨A, ?_⟩
  rintro ⟨f,hf,h⟩
  exact he ExpOriented (exponential_between hn) Bool
    ⟨f,fun b => b = true,hf,fun n => h _ (hp n).1 (hp n).2.1 (hp n).2.2⟩

noncomputable section
open scoped Classical

/-- On a law of masses t and 1−t, each attained record contributes its mass
times the two conditional probabilities. A zero mass contributes zero. -/
def conditionalProduct {Y : Type} (q : Rules → Y) (u v : Rules) (t : ℝ) : ℝ :=
  ∑ y ∈ ({q u, q v} : Finset Y),
    let a := if q u = y then t else 0
    let b := if q v = y then 1 - t else 0
    (a+b) * ((a/(a+b)) * (b/(a+b)))

theorem product_eq {Y : Type} (q : Rules → Y) (u v : Rules) (t : ℝ) :
    conditionalProduct q u v t = if q u = q v then t*(1-t) else 0 := by
  by_cases h : q u = q v
  · simp [conditionalProduct,h]
  · simp [conditionalProduct,h,Ne.symm h]

/-- The conditional product leaves the maximal fair-pair value exactly
until a supplementary reading tells the two inputs apart. -/
theorem fair_boundary {Y Z : Type} (q : Rules → Y) {u v : Rules}
    (hm : IsMergedPair q u v) (s : Rules → Z) :
    conditionalProduct q u v (1/2) = 1/4 ∧
    (conditionalProduct (fun x => (q x,s x)) u v (1/2) = 0 ↔
      Set.InjOn (fun x => (q x,s x)) ({u,v} : Set Rules)) := by
  rw [product_eq, product_eq, mergedPair_side_symbol hm s]
  by_cases hs : s u = s v
  · norm_num [hm.2,hs]
  · norm_num [hm.2,hs]

/-- The same record merges opposite cases outside every finite exception list. -/
theorem rta28_boundary :
    ∃ A : List ℕ, ∀ (Y : Type) [Primcodable Y] [Finite Y] (q : Rules → Y), Computable q →
      ∃ y, ∀ F : List Rules, ∃ u v : Rules,
        ProperPair u ∧ ProperPair v ∧ Over A u ∧ Over A v ∧
        StrTerminates u ∧ StrTerminates v ∧ u ∉ F ∧ v ∉ F ∧
        q u = y ∧ IsMergedPair q u v ∧ ExpOriented u ∧ ¬ ExpOriented v ∧
        conditionalProduct q u v (1/2) = 1/4 := by
  obtain ⟨A,hA⟩ := rta28_record
  refine ⟨A, ?_⟩
  intro Y _ _ q hq
  obtain ⟨y,hy⟩ := hA Y q hq
  refine ⟨y, fun F => ?_⟩
  obtain ⟨v,_,hv⟩ := hy F
  obtain ⟨i,j,hi,hj⟩ := halts_both
  obtain ⟨pi,ai,ti,fi,qi,ei⟩ := hv i
  obtain ⟨pj,aj,tj,fj,qj,ej⟩ := hv j
  have yes := ei.mpr hi
  have no := mt ej.mp hj
  have hm : IsMergedPair q (v i) (v j) := ⟨fun h => no (h ▸ yes), qi.trans qj.symm⟩
  exact ⟨v i,v j,pi,pj,ai,aj,ti,tj,fi,fj,qi,hm,yes,no,(fair_boundary q hm id).1⟩

end

end ObservationBoundary.Meta.MatrixTermination.Problem28
