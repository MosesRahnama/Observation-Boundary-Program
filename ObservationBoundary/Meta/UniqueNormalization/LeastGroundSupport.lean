import ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift

set_option autoImplicit false

/-!
# Normal representatives in a minimum ground support

The secondary cost counts positions whose subterms are not normal for
the original system. Smaller cost at one position gives smaller cost
in any enclosing context, even for a replacement by a larger term.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting
open ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift
open scoped Classical

variable {R G H : Rules} {a b : Entry} {x y z : T}

noncomputable def weight (R : Rules) : T → Nat
  | .var _ => 0
  | .app f xs =>
    if NormalForm R (.app f xs) then 0 else 1 + (xs.map (weight R)).sum

noncomputable def total (R G : Rules) : Nat :=
  (G.map (fun r => weight R r.lhs)).sum

def Optimal (R G : Rules) : Prop :=
  Least R G ∧ ∀ H, Least R H → total R G ≤ total R H

theorem optimum (h : ∃ G, Presents R G) : ∃ G, Optimal R G := by
  obtain ⟨G,hG⟩ := minimum h
  have w : ∃ k, ∃ H, Least R H ∧ total R H = k := ⟨_,G,hG,rfl⟩
  obtain ⟨H,q,e⟩ := Nat.find_spec w
  exact ⟨H,q,fun K p => e ▸ Nat.find_min' w ⟨K,p,rfl⟩⟩

theorem zero_iff : weight R x = 0 ↔ NormalForm R x := by
  cases x with
  | var v => exact iff_of_true (by rw [weight]) (NormalForm.var R v)
  | app f xs =>
    rw [weight]
    split
    · exact iff_of_true rfl (by assumption)
    · exact iff_of_false (by omega) (by assumption)

theorem cost_context (pre post : List T) (f : Nat) (lt : weight R y < weight R x) :
    weight R (.app f (pre ++ y :: post)) < weight R (.app f (pre ++ x :: post)) := by
  have n : ¬ NormalForm R (.app f (pre ++ x :: post)) := by
    intro h
    have eq := (zero_iff (R := R) (x := x)).mpr
      (MinimalRootConversion.child_normal h (by simp))
    omega
  simp only [weight,if_neg n]
  split <;> simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] <;> omega

theorem app_ground {f : Nat} {xs : List T} (h : ∀ t ∈ xs, Ground t) : Ground (.app f xs) := by
  intro v occ
  obtain ⟨a,ha,o⟩ := VarOccurs.app_inv occ
  exact h _ ha v o

theorem drop_at_subterm (sub : Subterm x y) (gy : Ground y) (gz : Ground z)
    (p : conv H x z) (lt : weight R z < weight R x) :
    ∃ y', Ground y' ∧ conv H y y' ∧ weight R y' < weight R y := by
  induction sub with
  | refl => exact ⟨z,gz,p,lt⟩
  | @arg a f xs ha _ ih =>
    obtain ⟨b,gb,e,low⟩ := ih (gy.of_arg ha)
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem ha
    refine ⟨_,app_ground ?_,conv.arg_congr _ f pre post e,cost_context pre post f low⟩
    intro t ht
    simp only [List.mem_append,List.mem_cons] at ht
    rcases ht with h|rfl|h
    · exact gy.of_arg (by simp [h])
    · exact gb
    · exact gy.of_arg (by simp [h])

theorem sum_drop {α : Type} (v w : α → Nat) (xs : List α)
    (ok : ∀ a ∈ xs, w a ≤ v a) :
    (xs.map w).sum ≤ (xs.map v).sum ∧
    ((∃ a ∈ xs, w a < v a) → (xs.map w).sum < (xs.map v).sum) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := ok _ (List.mem_cons_self ..)
    obtain ⟨le,sm⟩ := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    rintro ⟨t,ht,lt⟩
    rcases List.mem_cons.mp ht with rfl|mem
    · omega
    · have := sm ⟨_,mem,lt⟩
      omega

theorem subst_drop {σ τ : Subst Nat Nat} {v : Nat} (cheaper : weight R (τ v) < weight R (σ v))
    (same : ∀ a, a ≠ v → τ a = σ a) (t : T) :
    (VarOccurs v t → weight R (Subst.apply τ t) < weight R (Subst.apply σ t)) ∧
    weight R (Subst.apply τ t) ≤ weight R (Subst.apply σ t) := by
  have low : ∀ t : T, VarOccurs v t →
      weight R (Subst.apply τ t) < weight R (Subst.apply σ t) := by
    intro u
    induction u using Term.rec' with
    | hvar x =>
      intro o
      cases o
      exact cheaper
    | happ f xs ih =>
      intro occ
      obtain ⟨a,ha,oa⟩ := VarOccurs.app_inv occ
      have positive := ih a ha oa
      have notNormal : ¬ NormalForm R (.app f (xs.map (Subst.apply σ))) := by
        intro hn
        have h := (zero_iff (R := R) (x := Subst.apply σ a)).mpr
          (MinimalRootConversion.child_normal hn (List.mem_map_of_mem ha))
        omega
      have values : ∀ b ∈ xs, weight R (Subst.apply τ b) ≤ weight R (Subst.apply σ b) := by
        intro b hb
        by_cases h : VarOccurs v b
        · exact Nat.le_of_lt (ih b hb h)
        · have eq : Subst.apply τ b = Subst.apply σ b :=
            apply_eq_of_occurs_agree _ (fun w ow => same w (fun eq => h (eq ▸ ow)))
          rw [eq]
      have dec := (sum_drop (weight R ∘ Subst.apply σ) (weight R ∘ Subst.apply τ) xs
        values).2 ⟨_,ha,positive⟩
      simp only [Subst.apply_app,Subst.applyList_eq_map]
      simp only [weight,if_neg notNormal]
      split
      · omega
      · rw [List.map_map,List.map_map]
        omega
  refine ⟨low t,?_⟩
  by_cases h : VarOccurs v t
  · exact (low t h).le
  · have e : Subst.apply τ t = Subst.apply σ t :=
      apply_eq_of_occurs_agree _ (fun a ha => same a (fun eq => h (eq ▸ ha)))
    rw [e]

theorem local_minimum (h : Optimal R G) (hv : Legal R) (ha : a ∈ G)
    {r : Entry} (hr : r ∈ R) {σ : Subst Nat Nat}
    (l : a.lhs = Subst.apply σ r.lhs) (u : a.rhs = Subst.apply σ r.rhs)
    {v : Nat} (occ : VarOccurs v r.lhs) (gy : Ground y)
    (p : conv (G.erase a) (σ v) y) : weight R (σ v) ≤ weight R y := by
  by_contra! lt
  let τ : Subst Nat Nat := fun w => if w = v then y else σ w
  have diff : ∀ i, i ≠ v → τ i = σ i := fun i e => if_neg e
  have atv : τ v = y := if_pos rfl
  have all : ∀ i, VarOccurs i r.lhs → Ground (τ i) := by
    intro i o
    by_cases eq : i = v
    · rw [eq,atv];exact gy
    · rw [diff _ eq]
      have g := (h.1.1.1 _ ha).1
      rw [l] at g
      exact g.subterm (o.subterm_apply σ)
  have moves : ∀ i, VarOccurs i r.lhs → conv (G.erase a) (σ i) (τ i) := by
    intro i _
    by_cases eq : i = v
    · rw [eq,atv];exact p
    · rw [diff _ eq]
  have plus := (shift h.1 hv hr ha l u all moves).1
  have cost := h.2 _ plus
  have perm := (List.perm_cons_erase ha).map (fun t => weight R t.lhs)
  unfold total at cost
  rw [perm.sum_eq] at cost
  simp only [List.map_cons,List.sum_cons,l,instanceOf] at cost
  have lower := (subst_drop (σ := σ) (τ := τ) (v := v) (R := R)
    (by rw [atv]; exact lt) diff _).1 occ
  exact (Nat.not_lt_of_ge cost) (Nat.add_lt_add_right lower _)

theorem subterm_minimum (h : Optimal R G) (hv : Legal R) (ha : a ∈ G)
    {r : Entry} (hr : r ∈ R) {σ : Subst Nat Nat}
    (l : a.lhs = Subst.apply σ r.lhs) (u : a.rhs = Subst.apply σ r.rhs)
    {v : Nat} (occ : VarOccurs v r.lhs) (sub : Subterm x (σ v)) (gy : Ground y)
    (p : conv (G.erase a) x y) : weight R x ≤ weight R y := by
  by_contra! lt
  have g := (h.1.1.1 _ ha).1
  rw [l] at g
  obtain ⟨y',cl,e,low⟩ := drop_at_subterm sub (g.subterm (occ.subterm_apply σ)) gy p lt
  exact (Nat.not_lt_of_ge (local_minimum h hv ha hr l u occ cl e)) low

theorem nested_minimum (h : Optimal R G) (hv : Legal R) (hn : NonOmegaOverlapping R)
    (ha : a ∈ G) (hb : b ∈ G) (sub : ProperSubterm b.lhs a.lhs)
    (gy : Ground y) (p : conv (G.erase a) b.lhs y) : weight R b.lhs ≤ weight R y := by
  obtain ⟨r,hr,σ,l,u⟩ := (h.1.1.1 _ ha).2.2
  obtain ⟨q,hq,δ,t,_⟩ := (h.1.1.1 _ hb).2.2
  rw [l,t] at sub
  obtain ⟨v,occ,loc⟩ := variable_origin hn hr hq σ δ sub
  rw [← t] at loc
  exact subterm_minimum h hv ha hr l u occ loc gy p

theorem no_normal_representative (h : Optimal R G) (hv : Legal R)
    (hn : NonOmegaOverlapping R) (ha : a ∈ G) (hb : b ∈ G)
    (sub : ProperSubterm b.lhs a.lhs) (gy : Ground y) (ny : NormalForm R y) :
    ¬ conv (G.erase a) b.lhs y := by
  intro p
  have le := nested_minimum h hv hn ha hb sub gy p
  rw [zero_iff.mpr ny] at le
  exact (zero_iff.mp (Nat.eq_zero_of_le_zero le)) _
    (.root (h.1.1.1 b hb).2.2)

theorem active_target (h : Optimal R G) (hv : Legal R)
    (hn : NonOmegaOverlapping R) (ha : a ∈ G) (hb : b ∈ G)
    (sub : ProperSubterm b.lhs a.lhs) : ¬ NormalForm R b.rhs := by
  have diff : b ≠ a := by
    intro eq
    have lt := sub.size_lt
    rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  have u := h.1.1.1 b hb
  exact fun ny => no_normal_representative h hv hn ha hb sub u.2.1 ny
    (mem_eq (survives a hb diff) u.1 u.2.1)

theorem endpoint (h : Support R G) (k : Nat) (n : NormalForm R (atom k))
    (ne : atom k ≠ y) (p : conv G (atom k) y) : ∃ a ∈ G, a.rhs = atom k := by
  rcases Relation.ReflTransGen.cases_head p with e | ⟨z,f,_⟩
  · exact (ne e).elim
  have back : Step G z (atom k) := f.resolve_left (fun st => n z (include_step h st))
  obtain ⟨r,hr,s,_,eq⟩ := step_to_atom back
  exact ⟨r,hr,((fixed s _ (h r hr).2.1).symm.trans eq.symm)⟩

theorem third_rule (h : Optimal R G) (hv : Legal R) (hn : NonOmegaOverlapping R)
    (n0 : NormalForm R (atom 0)) (n1 : NormalForm R (atom 1)) :
    ∃ a ∈ G, ∃ b ∈ G, ProperSubterm b.lhs a.lhs ∧ ¬ NormalForm R b.rhs := by
  have ne : atom 0 ≠ atom 1 := by intro e; cases e
  obtain ⟨a,ha,b,hb,sub⟩ := required h.1.1.1 hn hv n0 n1 ne h.1.1.2
  exact ⟨a,ha,b,hb,sub,active_target h hv hn ha hb sub⟩

theorem minimum_three (h : Optimal R G) (hv : Legal R) (hn : NonOmegaOverlapping R)
    (n0 : NormalForm R (atom 0)) (n1 : NormalForm R (atom 1)) :
    3 ≤ G.length := by
  have ne : atom 0 ≠ atom 1 := by intro e;cases e
  obtain ⟨r,hr,er⟩ := endpoint h.1.1.1 0 n0 ne h.1.1.2
  obtain ⟨s,hs,es⟩ := endpoint h.1.1.1 1 n1 (Ne.symm ne) h.1.1.2.symm
  obtain ⟨_,_,b,hb,_,nb⟩ := third_rule h hv hn n0 n1
  have rs : r ≠ s := fun e => ne (er.symm.trans ((congrArg Rule.rhs e).trans es))
  have rb : r ≠ b := by
    intro e;subst b;exact nb (er.symm ▸ n0)
  have sb : s ≠ b := by
    intro e;subst b;exact nb (es.symm ▸ n1)
  have inc : ({r,s,b} : Finset Entry) ⊆ G.toFinset := by
    intro u hu
    apply List.mem_toFinset.mpr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hr
    · exact hs
    · exact hb
  have three : ({r,s,b} : Finset Entry).card = 3 := by simp [rs,rb,sb]
  rw [← three]
  exact (Finset.card_le_card inc).trans (List.toFinset_card_le G)

theorem different_rules (p : Presents R G) (hv : Legal R) (hn : NonOmegaOverlapping R)
    (n0 : NormalForm R (atom 0)) (n1 : NormalForm R (atom 1)) :
    3 ≤ G.toFinset.card := by
  obtain ⟨H,opt⟩ := optimum ⟨_,p⟩
  have dedup : Presents R G.dedup :=
    ⟨fun r hr => p.1 r (List.mem_dedup.mp hr),
      RuleFamily.finite_conv_mono (fun _ m => List.mem_dedup.mpr m) p.2⟩
  have eq : G.toFinset.card = G.dedup.length := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup G)]
    apply congrArg Finset.card
    ext u
    exact List.mem_toFinset.trans (List.mem_dedup.symm.trans List.mem_toFinset.symm)
  rw [eq]
  exact (minimum_three opt hv hn n0 n1).trans (opt.1.2 _ dedup)

theorem rule_bound {ts} (h : accepts R ts = true) {G}
    (m : Record R (atom 0) ts (atom 1) G) : 3 ≤ G.toFinset.card := by
  obtain ⟨hn,hv,n0,n1,_⟩ := (accepts_iff ..).mp h
  obtain ⟨s,p,_⟩ := recorded m
  exact different_rules ⟨s,p⟩ hv hn n0 n1

end ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport

#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.Optimal
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.optimum
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.zero_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.cost_context
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.app_ground
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.drop_at_subterm
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.sum_drop
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.subst_drop
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.local_minimum
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.subterm_minimum
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.nested_minimum
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.no_normal_representative
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.active_target
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.endpoint
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.third_rule
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.minimum_three
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.different_rules
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.rule_bound
