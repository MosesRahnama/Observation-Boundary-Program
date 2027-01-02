import ObservationBoundary.Meta.UniqueNormalization.SignatureExtension
import ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap
import ObservationBoundary.Meta.UniqueNormalization.RuleFamilySupport

set_option autoImplicit false

/-!
# Two fresh constant outcomes for a failure of the overlap condition

Only the two heads change. The proper subterms retain the original
variables, including every repeated occurrence. Two distinct constants
record the results of the two new rules. No relation on proof graphs is used.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap
open ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap

universe u v
variable {σ : Type u} {ν : Type v} {R : TRS σ ν}

abbrev Alphabet (σ : Type u) := Sum σ (Option Bool)

def old (f : σ) : Alphabet σ := .inl f
def headSym : Alphabet σ := .inr none
def mark (i : Bool) : Term (Alphabet σ) ν := .app (.inr (some i)) []

def entry (xs : List (Term σ ν)) : Term (Alphabet σ) ν :=
  .app headSym (xs.map (Term.mapSym old))

def probeRule (L : Bool → List (Term σ ν)) (i : Bool) : Rule (Alphabet σ) ν where
  lhs := entry (L i)
  rhs := mark i
  lhs_isApp := rfl

def extend (R : TRS σ ν) (L : Bool → List (Term σ ν)) : TRS (Alphabet σ) ν :=
  probeRule L false :: probeRule L true :: R.map (Rule.mapSym old)

def Legal (R : TRS σ ν) : Prop :=
  ∀ r ∈ R, ∀ x, VarOccurs x r.rhs → VarOccurs x r.lhs

def Protected (R : TRS σ ν) (xs : List (Term σ ν)) : Prop :=
  ∀ a ∈ xs, ∀ q, Subterm q a → q.isApp = true →
    ∀ s ∈ R, ¬ OmegaUnifiable q s.lhs

def Apart (f : σ) (L : Bool → List (Term σ ν)) : Prop :=
  ∀ i j, OmegaUnifiable (.app f (L i)) (.app f (L j)) → i = j

theorem member {L : Bool → List (Term σ ν)} {a : Rule (Alphabet σ) ν}
    (ha : a ∈ extend R L) :
    (∃ b ∈ R, a = Rule.mapSym old b) ∨ ∃ i, a = probeRule L i := by
  simp only [extend, List.mem_cons, List.mem_map] at ha
  rcases ha with eq|eq|⟨r,hr,eq⟩
  · exact .inr ⟨false,eq⟩
  · exact .inr ⟨true,eq⟩
  · exact .inl ⟨r,hr,eq.symm⟩

theorem legal (h : Legal R) (L : Bool → List (Term σ ν)) : Legal (extend R L) := by
  intro r hr x hx
  rcases member hr with ⟨a,ha,rfl⟩ | ⟨i,rfl⟩
  · exact VarOccurs.mapSym old (h _ ha x (VarOccurs.of_mapSym old hx))
  · change VarOccurs x (.app (.inr (some i) : Alphabet σ) []) at hx
    cases hx with | arg hem _ => simp at hem

def forget (f : σ) : Alphabet σ → σ := Sum.elim id (fun _ => f)

theorem forget_old (f : σ) (x : Term σ ν) :
    Term.mapSym (forget f) (Term.mapSym old x) = x := by
  rw [Term.mapSym_mapSym]
  exact Term.mapSym_id x

theorem forget_entry (f : σ) (xs : List (Term σ ν)) :
    Term.mapSym (forget f) (entry xs) = .app f xs := by
  simp only [entry,Term.mapSym_app,Term.mapSymList_eq_map,List.map_map]
  change Term.app f _ = _
  have h : (Term.mapSym (forget f) ∘ Term.mapSym old : Term σ ν → Term σ ν) = id :=
    funext (forget_old f)
  rw [h,List.map_id]

theorem old_left {q : Term σ ν} (hq : q.isApp = true)
    (xs : List (Term σ ν)) : ¬ OmegaUnifiable (Term.mapSym old q) (entry xs) := by
  intro hu
  cases q with
  | var x => simp at hq
  | app f as =>
    rw [Term.mapSym_app] at hu
    have bad := root_eq_of_omegaUnifiable hu
    cases bad

theorem sub_entry {q : Term (Alphabet σ) ν} {xs : List (Term σ ν)}
    (hq : Subterm q (entry xs)) :
    q = entry xs ∨ ∃ a ∈ xs, ∃ b, Subterm b a ∧ q = Term.mapSym old b := by
  unfold entry at *
  cases hq with
  | refl => exact .inl rfl
  | arg ha hs =>
    obtain ⟨a,ha0,rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,hb,eq⟩ := subterm_of_mapSym hs
    exact .inr ⟨a,ha0,b,hb,eq⟩

theorem no_overlap (h : NonOmegaOverlapping R) (f : σ)
    (L : Bool → List (Term σ ν)) (protect : ∀ i, Protected R (L i))
    (sep : Apart f L) : NonOmegaOverlapping (extend R L) := by
  intro r hr s hs q sub app uni
  rcases member hr with ⟨a,ha,rfl⟩|⟨i,rfl⟩
  · obtain ⟨t,ht,rfl⟩ := subterm_of_mapSym (g := old) sub
    rw [Term.isApp_mapSym] at app
    rcases member hs with ⟨b,hb,rfl⟩|⟨j,rfl⟩
    · have un := omegaUnifiable_mapSym (forget f) uni
      change OmegaUnifiable _ (Term.mapSym (forget f) (Term.mapSym old b.lhs)) at un
      rw [forget_old,forget_old] at un
      obtain ⟨rfl,eq⟩ := h a ha b hb t ht app un
      exact ⟨rfl,congrArg (Term.mapSym old) eq⟩
    · exact (old_left app _ uni).elim
  · rcases sub_entry (xs := L i) sub with eq | ⟨a,ha,t,ht,rfl⟩
    · subst q
      rcases member hs with ⟨b,hb,rfl⟩|⟨j,rfl⟩
      · exact (old_left b.lhs_isApp _ uni.symm).elim
      · have un := omegaUnifiable_mapSym (forget f) uni
        change OmegaUnifiable _ (Term.mapSym (forget f) (entry (L j))) at un
        rw [forget_entry,forget_entry] at un
        obtain rfl := sep i j un
        exact ⟨rfl,rfl⟩
    · rw [Term.isApp_mapSym] at app
      rcases member hs with ⟨b,hb,rfl⟩|⟨j,rfl⟩
      · have un := omegaUnifiable_mapSym (forget f) uni
        change OmegaUnifiable _ (Term.mapSym (forget f) (Term.mapSym old b.lhs)) at un
        rw [forget_old,forget_old] at un
        exact (protect i a ha t ht app b hb un).elim
      · exact (old_left app _ uni).elim

theorem output_normal (R : TRS σ ν) (L : Bool → List (Term σ ν)) (i : Bool) :
    NormalForm (extend R L) (mark i) := by
  intro z st
  rcases Step.app_inv st with ⟨r,hr,s,eq,_⟩ | ⟨pre,post,a,b,eq,_,_⟩
  · rcases member hr with ⟨r,_,rfl⟩|⟨j,rfl⟩
    · obtain ⟨g,xs,h⟩ := Rule.lhs_app r
      simp [Rule.mapSym,h,old] at eq
    · simp [probeRule,entry,mark,headSym] at eq
  · simp at eq

theorem probe_step (R : TRS σ ν) (L : Bool → List (Term σ ν)) (i : Bool) (s : Subst σ ν) :
    Step (extend R L) (entry ((L i).map (Subst.apply s))) (mark i) := by
  refine .root ⟨probeRule L i, ?_,Term.mapSubstSym old s,?_,?_⟩
  · cases i <;> simp [extend]
  · simp only [probeRule,entry,Subst.apply_app,Subst.applyList_eq_map,List.map_map]
    congr 2
    exact funext (Term.mapSym_apply old s)
  · rfl

theorem lifted_args {xs ys : List (Term σ ν)} (L : Bool → List (Term σ ν))
    (e : List.Forall₂ (conv R) xs ys) :
    conv (extend R L) (entry xs) (entry ys) := by
  apply conv.args
  induction e with
  | nil => exact .nil
  | cons a _ ih =>
    exact .cons (RuleFamily.finite_conv_mono (R := R.map (Rule.mapSym old))
      (by intro r h; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      (conv.mapSym old a)) ih

theorem output_conversion (L : Bool → List (Term σ ν)) (s t : Subst σ ν)
    (e : List.Forall₂ (conv R) ((L false).map (Subst.apply s)) ((L true).map (Subst.apply t))) :
    conv (extend R L) (mark false) (mark true) :=
  (conv.of_step (probe_step R L false s)).symm.trans
    ((lifted_args L e).trans (conv.of_step (probe_step R L true t)))

theorem protected_of_lhs (h : NonOmegaOverlapping R) {r : Rule σ ν} (hr : r ∈ R)
    {f : σ} {xs : List (Term σ ν)} (sub : Subterm (.app f xs) r.lhs) :
    Protected R xs := by
  intro a ha q hq app s hs uni
  have prop : ProperSubterm q (.app f xs) := ⟨f,xs,a,rfl,ha,hq⟩
  have deeper : Subterm q r.lhs := by
    have aux : ∀ t, Subterm (.app f xs) t → Subterm q t := by
      intro t st
      induction st with
      | refl => exact Subterm.of_properSubterm prop
      | arg he _ ih => exact .arg he ih
    exact aux _ sub
  have lt := lt_of_lt_of_le prop.size_lt sub.size_le
  have eq := (h _ hr _ hs _ deeper app uni).2
  rw [eq] at lt
  exact (Nat.lt_irrefl _ lt)

def DistinctConstants (R : TRS σ ν) : Prop :=
  ∃ a b : σ, a ≠ b ∧ NormalForm R (.app a []) ∧ NormalForm R (.app b []) ∧
    conv R (.app a []) (.app b [])

theorem promote (h : NonOmegaOverlapping R) (leg : Legal R)
    (bad : ¬ NoE R) :
    ∃ L, NonOmegaOverlapping (extend R L) ∧ Legal (extend R L) ∧
      DistinctConstants (extend R L) := by
  classical
  unfold NoE at bad
  push_neg at bad
  obtain ⟨r,hr,s,hs,q,hq,app,a,b,hbelow,nb⟩ := bad
  have disjoint : ¬ OmegaUnifiable q s.lhs := by
    intro hu
    obtain ⟨eq,el⟩ := h r hr s hs q hq app hu
    exact nb eq el
  cases q with
  | var x => simp at app
  | app f xs =>
    obtain ⟨g,ys,eg⟩ := Rule.lhs_app s
    rw [eg] at disjoint hbelow
    obtain ⟨k,as,bs,l,r',aligned⟩ := hbelow
    simp only [Subst.apply_app,Subst.applyList_eq_map,Term.app.injEq] at l r'
    obtain ⟨rfl,rfl⟩ := l
    obtain ⟨rfl,rfl⟩ := r'
    let L : Bool → List (Term σ ν) := fun i => if i then ys else xs
    have sep : Apart g L := by
      intro i j h
      cases i <;> cases j
      · rfl
      · exact (disjoint h).elim
      · exact (disjoint h.symm).elim
      · rfl
    have prot : ∀ i, Protected R (L i) := by
      intro i
      cases i
      · exact protected_of_lhs h hr hq
      · apply protected_of_lhs h hs (f := g)
        rw [eg]
        exact .refl _
    exact ⟨L,no_overlap h g L prot sep,legal leg L,
      ⟨.inr (some false),.inr (some true),(by intro e; cases e),
       output_normal R L false,output_normal R L true,output_conversion L a b aligned⟩⟩

def AllUnique (σ : Type u) (ν : Type v) : Prop :=
  ∀ R : TRS σ ν, NonOmegaOverlapping R → Legal R → UNconv R

def Separate (σ : Type u) (ν : Type v) : Prop :=
  ∀ R : TRS σ ν, NonOmegaOverlapping R → Legal R → ¬ DistinctConstants R

def AllNoE (σ : Type u) (ν : Type v) : Prop :=
  ∀ R : TRS σ ν, NonOmegaOverlapping R → Legal R → NoE R

theorem unique_separates (h : AllUnique σ ν) : Separate σ ν := by
  rintro R hR hv ⟨a,b,ne,na,nb,c⟩
  exact ne (Term.app.inj (h R hR hv _ _ na nb c)).1

theorem separate_excludes (h : Separate (Alphabet σ) ν) : AllNoE σ ν := by
  intro R hR hv
  by_contra bad
  obtain ⟨L,h1,h2,h3⟩ := promote hR hv bad
  exact h _ h1 h2 h3

theorem excludes_unique (h : AllNoE σ Nat) : AllUnique σ Nat := by
  intro R hR hv
  exact (unique_both hv (h R hR hv)).1

theorem separate_gives_both (h : Separate (Alphabet σ) Nat) (R : TRS σ Nat)
    (hn : NonOmegaOverlapping R) (hv : Legal R) :
    UNconv R ∧ UNred R := unique_both hv (separate_excludes h R hn hv)

theorem class_equivalence :
    (∀ α : Type u, AllUnique α Nat) ↔ (∀ α : Type u, Separate α Nat) :=
  ⟨fun h α => unique_separates (h α),fun h α => excludes_unique (separate_excludes (h (Alphabet α)))⟩

theorem overlap_equivalence :
    (∀ α : Type u, AllUnique α Nat) ↔ (∀ α : Type u, AllNoE α Nat) :=
  ⟨fun h α => separate_excludes (unique_separates (h (Alphabet α))),fun h α => excludes_unique (h α)⟩

theorem counterexample_transfer {T : TRS σ Nat} (hn : NonOmegaOverlapping T)
    (hv : Legal T) (bad : ¬ UNconv T) :
    ∃ L, NonOmegaOverlapping (extend T L) ∧ Legal (extend T L) ∧
      DistinctConstants (extend T L) :=
  promote hn hv (fun e => bad (unique_both hv e).1)

end ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension

#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.Alphabet
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.old
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.headSym
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.mark
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.entry
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.probeRule
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.extend
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.Legal
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.Protected
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.Apart
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.member
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.legal
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.forget
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.forget_old
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.forget_entry
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.old_left
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.sub_entry
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.no_overlap
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.output_normal
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.probe_step
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.lifted_args
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.output_conversion
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.protected_of_lhs
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.DistinctConstants
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.promote
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.AllUnique
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.Separate
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.AllNoE
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.unique_separates
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.separate_excludes
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.excludes_unique
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.separate_gives_both
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.class_equivalence
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.overlap_equivalence
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.counterexample_transfer
