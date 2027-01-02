/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.FixedAlphabet28
import ObservationBoundary.Meta.MatrixTermination.FiveStringRulesModel

set_option autoImplicit false

/-!
# Consequences of the closed arithmetic proof

A natural witness x corresponds to the positive witness x+1.
The conversion below expands products of sums without integer coefficients.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Problem28

def shiftedWord (w : List ℕ) : List (List ℕ) :=
  w.foldr (fun k q => mulP [[k],[]] q) [[]]

def shiftedSum (p : List (List ℕ)) : List (List ℕ) := p.flatMap shiftedWord

theorem shifted_value (m : ℕ → ℕ) (p : List (List ℕ)) :
    value m (shiftedSum p) = value (fun i => m i + 1) p := by
  have prod (w : List ℕ) :
      value m (shiftedWord w) = (w.map (fun i => m i + 1)).prod := by
    induction w with
    | nil => exact value_one _
    | cons k w ih =>
      change value m (mulP [[k], []] (shiftedWord w)) = _
      rw [value_mulP, ih, List.map_cons, List.prod_cons]
      congr 1
      simp [value]
  rw [shiftedSum, value_flatMap]
  unfold value
  exact congrArg List.sum (List.map_congr_left fun w _ => prod w)

theorem shifted_primrec : Primrec shiftedSum := by
  have hh : Primrec₂ (fun (_ : List ℕ) (a : ℕ × List (List ℕ)) =>
      mulP [[a.1],[]] a.2) :=
    (mulP_flat_primrec.comp
      (Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.const [])) (Primrec.const [[]])) (Primrec.snd.comp Primrec.snd)).to₂
  have hw : Primrec shiftedWord :=
    Primrec.list_foldr Primrec.id (Primrec.const [[]]) hh
  exact Primrec.list_flatMap Primrec.id (hw.comp Primrec.snd).to₂

theorem positive_to_natural : SolvablePos ℕ ≤₀ Solvable ℕ := by
  refine ⟨fun p => (shiftedSum p.1,shiftedSum p.2),
    (Primrec.pair (shifted_primrec.comp Primrec.fst) (shifted_primrec.comp Primrec.snd)).to_comp, ?_⟩
  intro p
  change SolvablePos ℕ p ↔ ∃ m : ℕ → ℕ, value m (shiftedSum p.1) = value m (shiftedSum p.2)
  simp only [shifted_value]
  constructor
  · rintro ⟨m,hm,he⟩
    refine ⟨fun i => m i - 1, ?_⟩
    rwa [show (fun i => m i - 1 + 1) = m from funext fun i => Nat.sub_add_cancel (hm i)]
  · rintro ⟨m,h⟩
    exact ⟨fun i => m i + 1, fun i => Nat.succ_pos _, h⟩

theorem natural_undecidable : ¬ ComputablePred (Solvable ℕ) :=
  fun h => positive_undecidable (ComputablePred.computable_of_manyOneReducible positive_to_natural h)

/-- The two decision problems on rules already oriented by a quadratic interpretation. -/
theorem fixed_dimension {D : ℕ} {J : Set (Fin D)} (hJ : J.Nonempty) :
    (¬ ∃ f : Rule → Bool, Computable f ∧
      ∀ c, TQuadOrientable c → (f c = true ↔ MonotoneOrientable ℕ D J 1 c)) ∧
    (¬ ∃ f : Rule → Bool, Computable f ∧
      ∀ c, TQuadOrientable c → (f c = true ↔ Orientable ℕ D J 1 c)) :=
  ⟨not_computable_fixed_monotone positive_undecidable hJ,
    not_computable_fixed natural_undecidable hJ⟩

theorem two_polynomial {X : Rules → Prop}
    (hX : X = LinOriented ∨ X = NatPolyOriented ∨ X = LinRemoves ∨ X = PolyRemoves) :
    NoPairAlgorithm X := not_computable_two_poly positive_undecidable hX

theorem two_fields {X : Rules → Prop}
    (hX : X = SysKPoly ℚ ∨ X = SysKPoly ℝ ∨ X = KRemoves ℚ ∨ X = KRemoves ℝ) :
    NoPairAlgorithm X := not_computable_two_fields positive_undecidable hX

theorem two_removals :
    NoPairAlgorithm LinRemovesAll ∧ NoPairAlgorithm PolyRemovesAll ∧
      NoPairAlgorithm (KRemovesAll ℚ) ∧ NoPairAlgorithm (KRemovesAll ℝ) :=
  not_computable_two_removals positive_undecidable

theorem two_exponential {X : Rules → Prop}
    (hX : X = ExpOriented ∨ X = BasicExpOriented ∨ X = ExpRemoves) :
    NoPairAlgorithm X := not_computable_two_exponential positive_undecidable hX

theorem two_tails {X : Rules → Prop}
    (hX : (∃ c, X = ExpOrientedFrom c ∨ X = ExpRemovesFrom c) ∨
      (X = fun rs => ∃ c, ExpOrientedFrom c rs) ∨ X = fun rs => ∃ c, ExpRemovesFrom c rs) :
    NoPairAlgorithm X := not_computable_two_exponential_from positive_undecidable hX

theorem five_rules (d : ℕ) {J : Set (Fin (d + 1))} (hJ : J.Nonempty) {X : Rules → Prop}
    (h1 : ∀ rs, (∃ I : Interpretation ℕ strSig (d + 1), I.IsMonotone J ∧
      ∀ ρ ∈ rs, I.Orients J 1 (strT ρ.1) (strT ρ.2)) → X rs)
    (h2 : ∀ rs, X rs → ∃ (J : Set (Fin (d + 1))) (δ : ℕ), 0 < δ ∧
      ∃ I : Interpretation ℕ strSig (d + 1), ∀ ρ ∈ rs, I.Orients J δ (strT ρ.1) (strT ρ.2)) :
    ¬ ∃ f : Rules → Bool, Computable f ∧
      ∀ rs, rs.length = 5 → StrTerminates rs → (f rs = true ↔ X rs) :=
  not_computable_five positive_undecidable d hJ h1 h2

/-- The promised one-term lower bound works for either domain convention. -/
theorem one_term_between {X : Rule → Prop}
    (h1 : ∀ p, (∀ c, ExpTermOrientable c (expCode p)) → X (expCode p))
    (h2 : ∀ p, X (expCode p) → ∃ c, ExpTermOrientable c (expCode p)) :
    ¬ ∃ f : Rule →. Bool, Partrec f ∧ ∀ p, ∃ b, b ∈ f (expCode p) ∧
      (b = true ↔ X (expCode p)) := by
  rintro ⟨f,hf,h⟩
  apply no_partial positive_undecidable expCode_primrec.to_comp hf
  intro p
  obtain ⟨b,hb,hb'⟩ := h p
  refine ⟨b,hb,hb'.trans ⟨?_,fun hs => h1 p fun c =>
    ((solvablePos_reduces_expTerm c).2.2 p).mp hs⟩⟩
  intro hx
  obtain ⟨c,hc⟩ := h2 p hx
  exact ((solvablePos_reduces_expTerm c).2.2 p).mpr hc

theorem one_term (c : ℕ) :
    ¬ ∃ f : Rule →. Bool, Partrec f ∧ ∀ x, TermTerminates x →
      ∃ b, b ∈ f x ∧ (b = true ↔ ExpTermOrientable c x) := by
  rintro ⟨f,hf,h⟩
  exact one_term_between (X := ExpTermOrientable c) (fun _ hall => hall c)
    (fun _ hx => ⟨c,hx⟩) ⟨f,hf,fun p => h _ ((solvablePos_reduces_expTerm c).2.1 p)⟩

/-- Variable support on the ten-argument construction. -/
theorem occ_binary {x : ℕ} (s t : Term (sig ℕ) ℕ) :
    Occurs x (bT s t) ↔ Occurs x s ∨ Occurs x t := by
  constructor
  · rintro ⟨i,hi⟩
    change Fin 2 at i
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨(0 : Fin 2),h⟩
    · exact ⟨(1 : Fin 2),h⟩

theorem occ_add {x : ℕ} (s t : Term (sig ℕ) ℕ) :
    Occurs x (aT s t) ↔ Occurs x s ∨ Occurs x t := by
  constructor
  · rintro ⟨i,hi⟩
    change Fin 2 at i
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨(0 : Fin 2),h⟩
    · exact ⟨(1 : Fin 2),h⟩

theorem one_variable (x k : ℕ) (t : T1) :
    (Occurs x (t.toT k) → k = x) ∧ (t.Full → k = x → Occurs x (t.toT k)) := by
  induction t with
  | x => exact ⟨id, fun _ => id⟩
  | o => exact ⟨fun ⟨i,_⟩ => (show Fin 0 from i).elim0, fun h => False.elim h⟩
  | z => exact ⟨fun ⟨i,_⟩ => (show Fin 0 from i).elim0, fun h => False.elim h⟩
  | u _ _ ih => exact ⟨fun ⟨_,hi⟩ => ih.1 hi, fun h hk => ⟨(0 : Fin 1),ih.2 h hk⟩⟩
  | a _ _ ih jh =>
    rw [T1.toT,occ_add]
    exact ⟨fun h => h.elim ih.1 jh.1, fun h hk => Or.inl (ih.2 h hk)⟩
  | b _ _ ih jh =>
    rw [T1.toT,occ_binary]
    exact ⟨fun h => h.elim ih.1 jh.1, fun h hk => Or.inl (ih.2 h hk)⟩

theorem spine_vars (x k : ℕ) (ts : List T1) (t : T1) (h : ∀ a ∈ ts, T1.Full a) (ht : t.Full) :
    Occurs x (spine ts t k) ↔ k ≤ x ∧ x ≤ k + ts.length := by
  induction ts generalizing k with
  | nil =>
    rw [spine, List.length_nil, Nat.add_zero, ← le_antisymm_iff]
    exact ⟨(one_variable x k t).1, (one_variable x k t).2 ht⟩
  | cons a r ih =>
    have e : Occurs x (a.toT k) ↔ k = x :=
      ⟨(one_variable x k a).1,(one_variable x k a).2 (h _ List.mem_cons_self)⟩
    rw [spine, occ_binary, e, ih _ fun s hs => h s (List.mem_cons_of_mem _ hs), List.length_cons]
    omega

theorem term_variables (p : Input) (x : ℕ) :
    (Occurs x (expL p) ↔ x < 10) ∧ (Occurs x (expR p) ↔ x < 10) := by
  have h := full_pairs p
  have len : (expArgumentPairs p).length = 9 := rfl
  constructor
  · unfold expL
    rw [spine_vars x _ _ _ (by
      intro t ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      exact (h _ hq).1) (by trivial),List.length_map,len]
    omega
  · unfold expR
    rw [spine_vars x _ _ _ (by
      intro t ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      exact (h _ hq).2) (by trivial),List.length_map,len]
    omega

theorem term_legal (p : Input) :
    (∀ x, expL p ≠ .var x) ∧ expL p ≠ expR p ∧
    (∀ x, Occurs x (expR p) → Occurs x (expL p)) := by
  refine ⟨fun x h => ?_, fun e => ?_, fun x h =>
    (term_variables p x).1.mpr ((term_variables p x).2.mp h)⟩
  · cases h
  · obtain ⟨I,h⟩ := expRule_oriented p
    rw [e] at h
    exact lt_irrefl _ (h (fun _ => 0) (fun _ => le_rfl))

/-- Two fixed affine witnesses, one per rule. Neither depends on the input equation. -/
def mark (i a n : ℕ) := if a = i then n+1 else n

def Individually (rs : Rules) : Prop :=
  ∃ r s, rs = [r,s] ∧
    (∀ n, wval (mark 0) r.2 n < wval (mark 0) r.1 n) ∧
    (∀ n, wval (mark 1) s.2 n < wval (mark 1) s.1 n)

theorem mark_exp (i a : ℕ) : StrictMono (mark i a) ∧ IsExp (mark i a) := by
  by_cases h : a = i
  · rw [show mark i a = fun x => x+1 from funext fun _ => if_pos h]
    exact ⟨fun _ _ he => Nat.succ_lt_succ he, .add .id (.const 1)⟩
  · rw [show mark i a = fun x => x from funext fun _ => if_neg h]
    exact ⟨strictMono_id, .id⟩

theorem mark_count (i n : ℕ) (w : List ℕ) : wval (mark i) w n = n + w.count i := by
  induction w with
  | nil => simp [wval]
  | cons a w ih =>
    by_cases ha : a = i
    · subst a
      simp [wval,mark,ih,Nat.add_assoc]
    · simp [wval, mark, ih, ha]

theorem fixed_individual {E : List Eqn} (he : Pure E) :
    Individually [tie1 E,tie2 E] := by
  have hr : ∀ i < 2, (E.flatMap (pathR [])).count i = 0 := fun i hi =>
    List.count_eq_zero.mpr fun h => by
      rcases flat_letters he (Or.inr (Or.inr h)) with h | h
      · exact List.not_mem_nil h
      · omega
  have hp : (E.flatMap (pathP [1,1])).count 0 = 0 := List.count_eq_zero.mpr fun h => by
    rcases flat_letters he (Or.inl h) with h | h
    · exact absurd h (by decide)
    · omega
  have hq : (E.flatMap (pathQ [0,0])).count 1 = 0 := List.count_eq_zero.mpr fun h => by
    rcases flat_letters he (Or.inr (Or.inl h)) with h | h
    · exact absurd h (by decide)
    · omega
  refine ⟨_,_,rfl,fun n => ?_,fun n => ?_⟩
  · rw [mark_count,mark_count]
    have a : ([0,0] : List ℕ).count 0 = 2 := rfl
    have b : ([1,1,4,4,4,1] : List ℕ).count 0 = 0 := rfl
    simp only [tie1,List.count_append,hr 0 (by decide),hp,a,b]
    omega
  · rw [mark_count,mark_count]
    have a : ([1,1,1,4,4,4] : List ℕ).count 1 = 3 := rfl
    have b : ([4,4,4,1] : List ℕ).count 1 = 1 := rfl
    have c : ([0,0] : List ℕ).count 1 = 0 := rfl
    simp only [tie2,List.count_append,hr 1 (by decide),hq,a,b,c]
    omega

theorem individual_decisions {r s : Rule} (h : Individually [r,s]) :
    decideExp r = true ∧ decideExp s = true := by
  obtain ⟨a,b,e,ha,hb⟩ := h
  simp only [List.cons.injEq,and_true] at e
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨(decide_oneExp _).mpr ⟨mark 0,mark_exp 0,by
    intro ρ hρ
    rwa [List.mem_singleton.mp hρ]⟩,
    (decide_oneExp _).mpr ⟨mark 1,mark_exp 1,by
    intro ρ hρ
    rwa [List.mem_singleton.mp hρ]⟩⟩

theorem individually_certified {S : ℕ → Prop} (h : REPred S) :
    ∃ (A : List ℕ) (u : ℕ → Rules), Primrec u ∧
      (∀ n, ProperPair (u n) ∧ Over A (u n) ∧ StrTerminates (u n) ∧ Individually (u n)) ∧
      ∀ X : Rules → Prop, Between u X → ∀ n, (S n ↔ X (u n)) := by
  obtain ⟨p,hp⟩ := enumerable_equation h
  refine ⟨alphabet p, family p, family_primrec p, fun n =>
    ⟨proper _,family_over _ _, tie_terminates _,fixed_individual (twice_pure _)⟩, ?_⟩
  intro X hX n
  exact (pinned_iff hp n).trans (recovered (t := pinned p) hX n)

end ObservationBoundary.Meta.MatrixTermination.Problem28
