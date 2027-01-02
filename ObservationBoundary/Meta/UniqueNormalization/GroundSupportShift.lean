import ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting

set_option autoImplicit false

/-!
# Minimal ground supports and replacement of a generator

The support is a list of ground instances. Minimality compares the number
of entries, independently of the length of every witnessing path. A
least list has no duplicates. Changing the substitution of one instance
by conversions over the remaining entries preserves the generated
conversion on all terms in both directions.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension

abbrev Entry := Rule Nat Nat
variable {R G H K : Rules} {a b : Entry} {x y : T}

def Presents (R G : Rules) : Prop := Support R G ∧ conv G (atom 0) (atom 1)

def Least (R G : Rules) : Prop :=
  Presents R G ∧ ∀ H, Presents R H → G.length ≤ H.length

theorem from_path {ts} (h : accepts R ts = true) : ∃ G, Presents R G := by
  obtain ⟨G,rec,_⟩ := supported h
  obtain ⟨hs,hc,_⟩ := recorded rec
  exact ⟨G,hs,hc⟩

theorem minimum (h : ∃ G, Presents R G) : ∃ G, Least R G := by
  classical
  obtain ⟨G,p⟩ := h
  have witnesses : ∃ k, ∃ H, Presents R H ∧ H.length = k := ⟨_,G,p,rfl⟩
  obtain ⟨H,q,e⟩ := Nat.find_spec witnesses
  exact ⟨H,q,fun K t => e ▸ Nat.find_min' witnesses ⟨K,t,rfl⟩⟩

theorem mem_eq (ha : a ∈ G) (ga : Ground a.lhs) (gb : Ground a.rhs) :
    conv G a.lhs a.rhs :=
  conv.of_step (.root ⟨a,ha,Term.var,(fixed _ _ ga).symm,(fixed _ _ gb).symm⟩)

theorem simulate_step (s : Support R G)
    (rep : ∀ r ∈ G, conv H r.lhs r.rhs) (e : Step G x y) : conv H x y := by
  induction e with
  | root hr =>
    obtain ⟨r,m,σ,rfl,rfl⟩ := hr
    rw [fixed σ _ (s r m).1,fixed σ _ (s r m).2.1]
    exact rep _ m
  | arg f pre post _ ih => exact conv.arg_congr _ f pre post ih

theorem simulate (s : Support R G)
    (rep : ∀ r ∈ G, conv H r.lhs r.rhs) (p : conv G x y) : conv H x y := by
  induction p with
  | refl => exact conv.refl _ _
  | tail _ st ih =>
    rcases st with h|h
    · exact ih.trans (simulate_step s rep h)
    · exact ih.trans (simulate_step s rep h).symm

theorem transport (h : Presents R G) (s : Support R H)
    (rep : ∀ r ∈ G, conv H r.lhs r.rhs) : Presents R H :=
  ⟨s,simulate h.1 rep h.2⟩

theorem cut (s : Support R G) (a : Entry) : Support R (G.erase a) :=
  fun _ hr => s _ (List.mem_of_mem_erase hr)

theorem survives (a : Entry) {b : Entry} (m : b ∈ G) (ne : b ≠ a) :
    b ∈ G.erase a := (List.mem_erase_of_ne ne).mpr m

theorem irredundant (h : Least R G) (ha : a ∈ G) :
    ¬ conv (G.erase a) a.lhs a.rhs := by
  intro e
  have q : Presents R (G.erase a) := by
    refine transport h.1 (cut h.1.1 a) ?_
    intro b hb
    by_cases eq : b = a
    · subst b;exact e
    · exact mem_eq (survives a hb eq) (h.1.1 b hb).1 (h.1.1 b hb).2.1
  have le := h.2 _ q
  have len := (List.perm_cons_erase ha).length_eq
  simp only [List.length_cons] at len
  omega

theorem nodup (h : Least R G) : G.Nodup := by
  have p : Presents R G.dedup := by
    refine ⟨fun r hr => h.1.1 r (List.mem_dedup.mp hr),?_⟩
    exact RuleFamily.finite_conv_mono (fun _ m => List.mem_dedup.mpr m) h.1.2
  have e := (List.dedup_sublist G).eq_of_length
    (Nat.le_antisymm (List.dedup_sublist G).length_le (h.2 _ p))
  exact e ▸ List.nodup_dedup G

theorem no_loop (h : Least R G) (ha : a ∈ G) : a.lhs ≠ a.rhs :=
  fun eq => irredundant h ha (eq ▸ conv.refl _ _)

theorem no_cycle (h : Least R G) (ha : a ∈ G) (hb : b ∈ G)
    (ne : b ≠ a) (e : a.lhs = b.rhs) (d : a.rhs = b.lhs) : False := by
  apply irredundant h ha
  rw [e,d]
  exact (mem_eq (survives _ hb ne) (h.1.1 b hb).1 (h.1.1 b hb).2.1).symm

theorem tail_up (a : Entry) (p : conv H x y) : conv (a :: H) x y :=
  RuleFamily.finite_conv_mono (fun _ m => List.mem_cons_of_mem _ m) p

theorem change_one (sa : Used R a) (sb : Used R b) (s : Support R H)
    (el : conv H a.lhs b.lhs) (er : conv H a.rhs b.rhs) (p : conv (a :: H) x y) :
    conv (b :: H) x y := by
  have support : Support R (a :: H) := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl|m
    · exact sa
    · exact s _ m
  refine simulate support ?_ p
  intro r hr
  rcases List.mem_cons.mp hr with rfl|m
  · have edge := mem_eq (show b ∈ b :: H from List.mem_cons_self ..) sb.1 sb.2.1
    exact (tail_up _ el).trans (edge.trans (tail_up _ er.symm))
  · exact tail_up _ (mem_eq m (s _ m).1 (s _ m).2.1)

theorem same_conversion (s : Support R G) (ha : a ∈ G) (sb : Used R b)
    (el : conv (G.erase a) a.lhs b.lhs) (er : conv (G.erase a) a.rhs b.rhs) :
    conv G x y ↔ conv (b :: G.erase a) x y := by
  have p := List.perm_cons_erase ha
  exact ⟨fun h => change_one (s _ ha) sb (cut s a) el er
     (RuleFamily.finite_conv_mono (fun _ m => p.mem_iff.mp m) h),
    fun h => RuleFamily.finite_conv_mono (fun _ m => p.mem_iff.mpr m)
     (change_one sb (s _ ha) (cut s a) el.symm er.symm h)⟩

theorem exchange (min : Least R G) (ha : a ∈ G) (sb : Used R b)
    (el : conv (G.erase a) a.lhs b.lhs) (er : conv (G.erase a) a.rhs b.rhs) :
    Least R (b :: G.erase a) ∧ ¬ conv (G.erase a) b.lhs b.rhs := by
  have e := (List.perm_cons_erase ha).length_eq
  constructor
  · refine ⟨⟨?_,(same_conversion min.1.1 ha sb el er).mp min.1.2⟩,?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|m
      · exact sb
      · exact cut min.1.1 a _ m
    · intro L p
      rw [List.length_cons]
      simp only [List.length_cons] at e
      exact e ▸ min.2 L p
  · exact fun e => irredundant min ha (el.trans (e.trans er.symm))

theorem new_source (det : Deterministic R) (min : Least R G) (ha : a ∈ G)
    (sb : Used R b) (el : conv (G.erase a) a.lhs b.lhs) (er : conv (G.erase a) a.rhs b.rhs)
    {c : Entry} (hc : c ∈ G.erase a) : b.lhs ≠ c.lhs := by
  intro eq
  have sc := cut min.1.1 a _ hc
  have rb := det _ _ _ sb.2.2 (by rw [eq];exact sc.2.2)
  apply (exchange min ha sb el er).2
  rw [eq,rb]
  exact mem_eq hc sc.1 sc.2.1

def instanceOf (r : Entry) (σ : Subst Nat Nat) : Entry where
  lhs := Subst.apply σ r.lhs
  rhs := Subst.apply σ r.rhs
  lhs_isApp := by obtain ⟨f,xs,e⟩ := Rule.lhs_app r;rw [e,Subst.apply_app]; rfl

theorem ground_apply (t : T) (σ : Subst Nat Nat)
    (h : ∀ x, VarOccurs x t → Ground (σ x)) : Ground (Subst.apply σ t) := by
  intro v hv
  obtain ⟨x,hx,occ⟩ := VarOccurs.of_apply hv
  exact h x hx v occ

theorem supported_instance {r : Entry} (hr : r ∈ R) (hv : Legal R) (σ : Subst Nat Nat)
    (h : ∀ x, VarOccurs x r.lhs → Ground (σ x)) : Used R (instanceOf r σ) :=
  ⟨ground_apply _ _ h,ground_apply _ _ (fun _ m => h _ (hv _ hr _ m)),r,hr,σ,rfl,rfl⟩

theorem shift (h : Least R G) (hv : Legal R) {r : Entry} (hr : r ∈ R)
    {σ τ : Subst Nat Nat} (ha : a ∈ G) (l : a.lhs = Subst.apply σ r.lhs)
    (u : a.rhs = Subst.apply σ r.rhs)
    (closed : ∀ z, VarOccurs z r.lhs → Ground (τ z))
    (moves : ∀ z, VarOccurs z r.lhs → conv (G.erase a) (σ z) (τ z)) :
    Least R (instanceOf r τ :: G.erase a) ∧
    (∀ s t, conv G s t ↔ conv (instanceOf r τ :: G.erase a) s t) ∧
    ¬ conv (G.erase a) (Subst.apply τ r.lhs) (Subst.apply τ r.rhs) := by
  have m := supported_instance hr hv τ closed
  have left : conv (G.erase a) a.lhs (instanceOf r τ).lhs := by
    rw [l];exact conv_apply_pointwise r.lhs moves
  have right : conv (G.erase a) a.rhs (instanceOf r τ).rhs := by
    rw [u];exact conv_apply_pointwise r.rhs (fun _ j => moves _ (hv _ hr _ j))
  have w := exchange h ha m left right
  exact ⟨w.1,fun _ _ => same_conversion h.1.1 ha m left right,w.2⟩

theorem collision_free (h : Least R G) (hv : Legal R) (hn : NonOmegaOverlapping R)
    {r : Entry} (hr : r ∈ R) {σ τ : Subst Nat Nat} (ha : a ∈ G)
    (l : a.lhs = Subst.apply σ r.lhs) (u : a.rhs = Subst.apply σ r.rhs)
    (closed : ∀ z, VarOccurs z r.lhs → Ground (τ z))
    (moves : ∀ z, VarOccurs z r.lhs → conv (G.erase a) (σ z) (τ z))
    (hb : b ∈ G.erase a) : Subst.apply τ r.lhs ≠ b.lhs := by
  intro eq
  have sh := shift h hv hr ha l u closed moves
  have e := cut h.1.1 a b hb
  have root : rootStep R (Subst.apply τ r.lhs) (Subst.apply τ r.rhs) := ⟨r,hr,τ,rfl,rfl⟩
  have rhs := deterministic hn hv _ _ _ root (by rw [eq]; exact e.2.2)
  apply sh.2.2
  rw [eq,rhs]
  exact mem_eq hb e.1 e.2.1

end ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift

#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.Entry
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.Presents
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.Least
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.from_path
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.minimum
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.mem_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.simulate_step
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.simulate
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.transport
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.cut
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.survives
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.irredundant
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.nodup
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.no_loop
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.no_cycle
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.tail_up
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.change_one
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.same_conversion
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.exchange
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.new_source
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.instanceOf
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.ground_apply
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.supported_instance
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.shift
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.collision_free
