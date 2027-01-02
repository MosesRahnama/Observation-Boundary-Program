import ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck

set_option autoImplicit false

/-!
# A nested pair in every ground support of a counterexample

A supporting list records the contracted subterms, not the enclosing
terms. Every occurrence comes from a single instance of an original rule.
The proof is independent of any choice of parents in a proof graph.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck

variable {R G : Rules} {x y : T}

def Used (R : Rules) (r : Rule Nat Nat) : Prop :=
  Ground r.lhs ∧ Ground r.rhs ∧ rootStep R r.lhs r.rhs

def Support (R G : Rules) : Prop := ∀ r ∈ G, Used R r

def Nested (G : Rules) : Prop :=
  ∃ a ∈ G, ∃ b ∈ G, ProperSubterm b.lhs a.lhs

theorem fixed (s : Subst Nat Nat) (x : T) (h : Ground x) : Subst.apply s x = x := by
  induction x using Term.rec' with
  | hvar v => exact (h v .here).elim
  | happ f xs ih =>
    simp only [Subst.apply_app,Subst.applyList_eq_map]
    congr 1
    exact (List.map_congr_left (g := id) (fun a ha => ih a ha (h.of_arg ha))).trans (List.map_id _)

theorem instance_step (h : Step R x y) (gx : Ground x) (gy : Ground y) :
    ∃ r, Used R r ∧ Step [r] x y := by
  induction h with
  | @root x y st =>
    let r : Rule Nat Nat := ⟨x,y,gx.isApp⟩
    exact ⟨r,⟨gx,gy,st⟩,.root ⟨r,by simp,Term.var,
      (fixed _ x gx).symm,(fixed _ y gy).symm⟩⟩
  | @arg f pre post a b st ih =>
    obtain ⟨r,hr,one⟩ := ih (gx.of_arg (a := a) (by simp)) (gy.of_arg (a := b) (by simp))
    exact ⟨r,hr,.arg f pre post one⟩

inductive Record (R : Rules) (x : T) : List T → T → Rules → Prop where
  | nil : Record R x [] x []
  | snoc {ts y z G r} (p : Record R x ts y G) (a : Used R r)
      (e : convStep [r] y z) : Record R x (ts ++ [z]) z (r :: G)

theorem record {ts} (p : Path R x ts y) (gx : Ground x) (all : ∀ t ∈ ts, Ground t) :
    Ground y ∧ ∃ G, Record R x ts y G := by
  induction p with
  | nil => exact ⟨gx,[],.nil⟩
  | @snoc ts y z _ h ih =>
    obtain ⟨gy,G,old⟩ := ih (fun t m => all t (List.mem_append_left _ m))
    have gz := all z (by simp)
    refine ⟨gz,?_⟩
    rcases h with f|b
    · obtain ⟨r,hr,st⟩ := instance_step f gy gz
      exact ⟨_,.snoc old hr (.inl st)⟩
    · obtain ⟨r,hr,st⟩ := instance_step b gz gy
      exact ⟨_,.snoc old hr (.inr st)⟩

theorem recorded {ts} (p : Record R x ts y G) :
    Support R G ∧ conv G x y ∧ G.length = ts.length := by
  induction p with
  | nil => exact ⟨(by intro r hr;cases hr),conv.refl _ _,rfl⟩
  | @snoc ts y z G r _ a e ih =>
    refine ⟨?_,?_,by simp [ih.2.2]⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl|m
      · exact a
      · exact ih.1 _ m
    · have former := RuleFamily.finite_conv_mono
        (S := r :: G) (fun _ h => List.mem_cons_of_mem _ h) ih.2.1
      exact former.trans (RuleFamily.finite_conv_mono
        (fun b hb => by simp at hb; simp [hb]) (conv.single e))

theorem include_step (s : Support R G) (st : Step G x y) : Step R x y := by
  induction st with
  | root h =>
    obtain ⟨r,hr,a,rfl,rfl⟩ := h
    obtain ⟨l,rhs,root⟩ := s _ hr
    rw [fixed a _ l,fixed a _ rhs]
    exact .root root
  | arg f pre post _ ih => exact .arg f pre post ih

theorem deterministic (h : NonOmegaOverlapping R) (v : Legal R) : Deterministic R := by
  rintro x y z ⟨a,ha,s,ex,ey⟩ ⟨b,hb,t,fx,fz⟩
  have u := OmegaUnifiable.of_unifiable (s := a.lhs) (t := b.lhs) ⟨s,t,ex.symm.trans fx⟩
  obtain ⟨rfl,_⟩ := h a ha b hb _ (.refl _) a.lhs_isApp u
  rw [ey,fz]
  exact apply_eq_of_occurs_agree _ (fun w hw =>
    agree_on_occurs_of_apply_eq _ (ex.symm.trans fx) _ (v _ ha w hw))

theorem hub_ground (r : Rule Nat Nat) (g : Ground r.lhs) : (hubCRule r).lhs = r.lhs := by
  obtain ⟨_,ρ,h,_,_,_⟩ := hubCRule_linearizesRule r
  have gg : Ground (hubCRule r).lhs := by
    intro a ha
    have k := VariableReduction.collect ρ a _ ha
    rw [h] at k
    exact g _ k
  have id (t : T) (ht : Ground t) : Term.mapVar ρ t = t := by
    induction t using Term.rec' with
    | hvar x => exact (ht _ .here).elim
    | happ f xs ih =>
      simp only [Term.mapVar_app,Term.mapVarList_eq_map]
      congr 1
      exact (List.map_congr_left (g := id) (fun a ha => ih a ha (ht.of_arg ha))).trans
        (List.map_id _)
  exact (id _ gg).symm.trans h

theorem antichain (s : Support R G) (det : Deterministic R)
    (free : ¬ Nested G) : UNconv G := by
  apply UNconv_of_linHub_nonOverlapping
  · intro r hr a h
    exact ((s _ hr).2.1 _ h).elim
  intro r hr t ht q sub _ a b eq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  have gi := (s _ hi).1
  have gj := (s _ hj).1
  rw [hub_ground _ gi] at sub ⊢
  rw [hub_ground _ gj,fixed a q (gi.subterm sub),fixed b _ gj] at eq
  rcases sub.eq_or_properSubterm with sq|pr
  · have e : i.lhs = j.lhs := sq.symm.trans eq
    have f : i.rhs = j.rhs := det i.lhs i.rhs j.rhs (s _ hi).2.2 (by rw [e];exact (s _ hj).2.2)
    have ij : i = j := by cases i;cases j;simp_all
    exact ⟨congrArg hubCRule ij,sq⟩
  · exact (free ⟨_,hi,_,hj,eq ▸ pr⟩).elim

theorem locate (σ : Subst Nat Nat) (t : T) {q : T} (sub : Subterm q (Subst.apply σ t)) :
    (∃ a, VarOccurs a t ∧ Subterm q (σ a)) ∨
    (∃ u, Subterm u t ∧ u.isApp = true ∧ q = Subst.apply σ u) := by
  induction t using Term.rec' with
  | hvar a => exact .inl ⟨a,.here,sub⟩
  | happ f ts ih =>
    rw [Subst.apply_app,Subst.applyList_eq_map] at sub
    cases sub with
    | refl =>
      exact .inr ⟨_,.refl _,rfl,by rw [Subst.apply_app,Subst.applyList_eq_map]⟩
    | arg h st =>
      obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
      rcases ih _ m st with ⟨x,occ,below⟩|⟨u,sub,app,eq⟩
      · exact .inl ⟨x,.arg m occ,below⟩
      · exact .inr ⟨u,.arg m sub,app,eq⟩

theorem variable_origin (hn : NonOmegaOverlapping R) {a b : Rule Nat Nat}
    (ha : a ∈ R) (hb : b ∈ R) (σ τ : Subst Nat Nat)
    (sub : ProperSubterm (Subst.apply τ b.lhs) (Subst.apply σ a.lhs)) :
    ∃ x, VarOccurs x a.lhs ∧ Subterm (Subst.apply τ b.lhs) (σ x) := by
  rcases locate σ a.lhs (Subterm.of_properSubterm sub) with occ | ⟨u,h,app,eq⟩
  · exact occ
  obtain ⟨_,e⟩ := hn a ha b hb _ h app (OmegaUnifiable.of_unifiable ⟨σ,τ,eq.symm⟩)
  rw [e] at eq
  have lt := sub.size_lt
  rw [eq] at lt
  exact (Nat.lt_irrefl _ lt).elim

theorem required (s : Support R G) (hn : NonOmegaOverlapping R) (v : Legal R)
    (nx : NormalForm R x) (ny : NormalForm R y) (ne : x ≠ y) (p : conv G x y) :
    Nested G := by
  by_contra free
  exact ne (antichain s (deterministic hn v) free x y
    (fun _ st => nx _ (include_step s st)) (fun _ st => ny _ (include_step s st)) p)

theorem forced {ts : List T} (h : accepts R ts = true) {G : Rules}
    (rec : Record R (atom 0) ts (atom 1) G) :
    ∃ a ∈ G, ∃ b ∈ G, ProperSubterm b.lhs a.lhs ∧
      ∀ r ∈ R, ∀ σ : Subst Nat Nat, a.lhs = Subst.apply σ r.lhs →
      ∃ x, VarOccurs x r.lhs ∧ Subterm b.lhs (σ x) := by
  obtain ⟨hn,v,nx,ny,_⟩ := (accepts_iff ..).mp h
  obtain ⟨s,p,_⟩ := recorded rec
  obtain ⟨a,ha,b,hb,sub⟩ := required s hn v nx ny (by intro e;cases e) p
  refine ⟨a,ha,b,hb,sub,?_⟩
  intro r hr σ eq
  obtain ⟨t,ht,τ,eb,_⟩ := (s _ hb).2.2
  rw [eb,eq] at sub
  rw [eb]
  exact variable_origin hn hr ht σ τ sub

theorem supported {ts : List T} (h : accepts R ts = true) :
    ∃ G, Record R (atom 0) ts (atom 1) G ∧ G.length = ts.length ∧ Nested G := by
  obtain ⟨_,_,_,_,p,closed⟩ := (accepts_iff ..).mp h
  have g : Ground (atom 0) := by
    intro x hx
    cases hx with | arg he _ => simp at he
  obtain ⟨_,G,rec⟩ := record p g closed
  obtain ⟨a,ha,b,hb,sub,_⟩ := forced h rec
  exact ⟨G,rec,(recorded rec).2.2,_,ha,_,hb,sub⟩

theorem step_to_atom {k : Nat} (st : Step R x (atom k)) : rootStep R x (atom k) := by
  generalize eq : atom k = y at st
  cases st with
  | root h => exact h
  | arg f pre post _ => simp [atom] at eq

theorem length_bound {ts : List T} (h : accepts R ts = true) : 3 ≤ ts.length := by
  obtain ⟨hn,v,nx,ny,p,_⟩ := (accepts_iff ..).mp h
  have q := follow_iff.mpr p
  have ne : atom 0 ≠ atom 1 := by intro eq;cases eq
  cases ts with
  | nil => exact (ne (of_decide_eq_true (show decide (atom 0 = atom 1) = true from q))).elim
  | cons a ts =>
    cases ts with
    | nil =>
      simp only [follow,Bool.and_eq_true,adjacent_iff,decide_eq_true_eq] at q
      obtain ⟨e,rfl⟩ := q
      exact (e.elim (nx _) (ny _)).elim
    | cons b tail =>
      cases tail with
      | cons => simp
      | nil =>
        simp only [follow,Bool.and_eq_true,adjacent_iff,decide_eq_true_eq] at q
        obtain ⟨l,r,rfl⟩ := q
        have s := step_to_atom (l.resolve_left (nx _))
        have t := step_to_atom (r.resolve_right (ny _))
        exact (ne (deterministic hn v _ _ _ s t)).elim

end ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting

#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.Used
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.Support
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.Nested
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.fixed
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.instance_step
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.Record
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.record
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.recorded
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.include_step
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.deterministic
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.hub_ground
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.antichain
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.locate
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.variable_origin
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.required
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.forced
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.supported
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.step_to_atom
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.length_bound
