import ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure

set_option autoImplicit false

/-!
# A path-free test for one proposed ground support

Stage zero merges the ground equations. Each subsequent sweep computes
the equal-argument pairs from the preceding partition and merges their
classes. The representative remains a term in the finite carrier.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting
open ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift
open ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure

abbrev Key := T → T
abbrev Pairs := List (T × T)
variable {G R : Rules} {k : Key} {x y : T} {ps : Pairs}

def classesOf (G : Rules) (k : Key) : Finset T := (bank G).toFinset.image k

def fuse (k : Key) (x y : T) : Key :=
  let a := k x
  let b := k y
  if a = b then k else fun z =>
    let c := k z
    if c = b then a else c

theorem fuse_eq (k : Key) (x y z : T) :
    fuse k x y z = if k z = k y then k x else k z := by
  by_cases e : k x = k y
  · simp only [fuse,e,if_true]
    split
    · assumption
    · rfl
  · simp only [fuse,e,if_false]

def merge : Pairs → Key → Key
  | [],k => k
  | p :: ps,k => merge ps (fuse k p.1 p.2)

def Sound (G : Rules) (k : Key) : Prop := ∀ x y, k x = k y → Local G x y
def Good (G : Rules) (ps : Pairs) : Prop :=
  ∀ p ∈ ps, p.1 ∈ bank G ∧ p.2 ∈ bank G ∧ Local G p.1 p.2

theorem tail_good {p : T × T} (h : Good G (p :: ps)) : Good G ps :=
  fun _ m => h _ (List.mem_cons_of_mem _ m)

theorem fuse_sound (h : Sound G k) (p : Local G x y) : Sound G (fuse k x y) := by
  intro a b e
  have i := (local_closed G).equiv
  simp only [fuse_eq] at e
  split at e <;> split at e
  · rename_i aa bb
    exact h _ _ (aa.trans bb.symm)
  · rename_i aa _
    exact i.trans (h _ _ aa) (i.trans (i.symm p) (h _ _ e))
  · rename_i _ bb
    exact i.trans (h _ _ e) (i.trans p (i.symm (h _ _ bb)))
  · exact h _ _ e

theorem merged_sound (h : Sound G k) (ok : Good G ps) : Sound G (merge ps k) := by
  induction ps generalizing k with
  | nil => exact h
  | cons p ps ih =>
    exact ih (fuse_sound h (ok p (List.mem_cons_self ..)).2.2) (tail_good ok)

theorem retains (ps : Pairs) (e : k x = k y) : merge ps k x = merge ps k y := by
  induction ps generalizing k with
  | nil => exact e
  | cons p ps ih =>
    apply ih
    simp only [fuse_eq,e]

theorem identifies (k : Key) (m : (x,y) ∈ ps) : merge ps k x = merge ps k y := by
  induction ps generalizing k with
  | nil => cases m
  | cons p ps ih =>
    rw [merge]
    rcases List.mem_cons.mp m with eq|st
    · subst p
      apply retains
      simp [fuse_eq]
    · exact ih _ st

theorem fuse_subset (hx : x ∈ bank G) (k : Key) (y : T) :
    classesOf G (fuse k x y) ⊆ classesOf G k := by
  intro b hb
  obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp hb
  rw [fuse_eq]
  split
  · exact Finset.mem_image_of_mem k (List.mem_toFinset.mpr hx)
  · exact Finset.mem_image_of_mem k m

theorem merge_subset (k : Key) (ok : Good G ps) :
    classesOf G (merge ps k) ⊆ classesOf G k := by
  induction ps generalizing k with
  | nil => exact Finset.Subset.refl _
  | cons p ps ih =>
    exact Finset.Subset.trans (ih _ (tail_good ok))
      (fuse_subset (ok p (List.mem_cons_self ..)).1 _ _)

theorem merge_progress (k : Key) (ok : Good G ps) :
    merge ps k = k ∨ (classesOf G (merge ps k)).card < (classesOf G k).card := by
  induction ps generalizing k with
  | nil => exact .inl rfl
  | cons p ps ih =>
    obtain ⟨hx,hy,_⟩ := ok _ (List.mem_cons_self ..)
    rw [merge]
    by_cases eq : k p.1 = k p.2
    · have same : fuse k p.1 p.2 = k := by
        funext a
        rw [fuse_eq]
        split
        · rename_i m;exact eq.trans m.symm
        · rfl
      rw [same]
      exact ih k (tail_good ok)
    · right
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      have sub := merge_subset (fuse k p.1 p.2) (tail_good ok)
      refine ⟨Finset.Subset.trans sub (fuse_subset hx _ _),?_⟩
      intro same
      have was : k p.2 ∈ classesOf G k := Finset.mem_image_of_mem k (List.mem_toFinset.mpr hy)
      rw [← same] at was
      obtain ⟨z,_,e⟩ := Finset.mem_image.mp (sub was)
      simp only [fuse_eq] at e
      split at e
      · exact eq e
      · contradiction

def roots (G : Rules) : Pairs := G.map (fun r => (r.lhs,r.rhs))

theorem good_roots (G : Rules) : Good G (roots G) := by
  intro p m
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
  exact ⟨(sides hr).1,(sides hr).2,(local_closed G).root _ hr⟩

def enabled (k : Key) : T → T → Bool
  | .app f xs,.app g ys => decide (f = g ∧ xs.map k = ys.map k)
  | _,_ => false

def links (G : Rules) (k : Key) : Pairs :=
  ((bank G).flatMap (fun a => (bank G).map (fun b => (a,b)))).filter
    (fun p => enabled k p.1 p.2)

theorem link_iff : (x,y) ∈ links G k ↔ x ∈ bank G ∧ y ∈ bank G ∧ enabled k x y = true := by
  simp only [links,List.mem_filter,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a,ha,b,hb,rfl,rfl⟩,e⟩
    exact ⟨ha,hb,e⟩
  · rintro ⟨hx,hy,e⟩
    exact ⟨⟨_,hx,_,hy,rfl,rfl⟩,e⟩

theorem args_eq (h : Sound G k) {xs ys : List T} (eq : xs.map k = ys.map k) :
    List.Forall₂ (Local G) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => exact .nil | cons => simp at eq
  | cons a as ih =>
    cases ys with
    | nil => simp at eq
    | cons b bs =>
      simp only [List.map_cons,List.cons.injEq] at eq
      exact .cons (h _ _ eq.1) (ih eq.2)

theorem good_links (h : Sound G k) : Good G (links G k) := by
  rintro ⟨x,y⟩ m
  obtain ⟨hx,hy,e⟩ := link_iff.mp m
  refine ⟨hx,hy,?_⟩
  cases x with
  | var => cases e
  | app f xs =>
    cases y with
    | var => cases e
    | app g ys =>
      simp only [enabled,decide_eq_true_eq] at e
      obtain ⟨rfl,eq⟩ := e
      exact (local_closed G).app _ _ _ hx hy (args_eq h eq)

def stage (G : Rules) : Nat → Key
  | 0 => merge (roots G) id
  | n+1 => let k := stage G n; merge (links G k) k

theorem stage_sound (G : Rules) (n : Nat) : Sound G (stage G n) := by
  induction n with
  | zero =>
    apply merged_sound _ (good_roots G)
    intro x y e
    change x = y at e
    subst y
    exact (local_closed G).equiv.refl _
  | succ n ih => exact merged_sound ih (good_links ih)

theorem root_equal (G : Rules) (n : Nat) {r} (m : r ∈ G) :
    stage G n r.lhs = stage G n r.rhs := by
  induction n with
  | zero => exact identifies id (List.mem_map_of_mem (f := fun s : Entry => (s.lhs,s.rhs)) m)
  | succ n ih => exact retains _ ih

theorem link_equal (G : Rules) (n : Nat) {f : Nat} {xs ys : List T}
    (hx : Term.app f xs ∈ bank G) (hy : Term.app f ys ∈ bank G)
    (eq : xs.map (stage G n) = ys.map (stage G n)) :
    stage G (n+1) (.app f xs) = stage G (n+1) (.app f ys) := by
  apply identifies
  exact link_iff.mpr ⟨hx,hy,by simp [enabled,eq]⟩

theorem decreases (G : Rules) (n : Nat) :
    stage G (n+1) = stage G n ∨
    (classesOf G (stage G (n+1))).card < (classesOf G (stage G n)).card :=
  merge_progress _ (good_links (stage_sound G n))

theorem stays (G : Rules) {n : Nat} (h : stage G (n+1) = stage G n) (k : Nat) :
    stage G (n+k) = stage G n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,stage,ih]
    exact h

theorem stationary (G : Rules) :
    ∃ n < (bank G).length, stage G (n+1) = stage G n := by
  by_contra! bad
  have count : ∀ m ≤ (bank G).length, (classesOf G (stage G m)).card + m ≤ (bank G).length := by
    intro m
    induction m with
    | zero =>
      intro _
      exact Finset.card_image_le.trans (List.toFinset_card_le _)
    | succ n ih =>
      intro hn
      have lt := (decreases G n).resolve_left (bad n hn)
      have le := ih (by omega)
      omega
  have pos : 0 < (classesOf G (stage G (bank G).length)).card :=
    Finset.card_pos.mpr ⟨_,Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (first G))⟩
  have le := count _ (le_refl _)
  omega

theorem stable (G : Rules) :
    stage G ((bank G).length + 1) = stage G (bank G).length := by
  obtain ⟨n,hn,h⟩ := stationary G
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hn.le
  rw [e,Nat.add_assoc,stays G h,stays G h]

theorem lists_match {xs ys : List T} (h : List.Forall₂ (fun x y => k x = k y) xs ys) :
    xs.map k = ys.map k := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp only [List.map_cons,e,ih]

theorem saturated (G : Rules) :
    Admissible G (fun x y => stage G (bank G).length x = stage G (bank G).length y) where
  equiv := ⟨fun _ => rfl, fun e => Eq.symm e, fun e t => Eq.trans e t⟩
  root := fun _ h => root_equal _ _ h
  app := by
    intro f xs ys hx hy eq
    have r := link_equal G (bank G).length hx hy (lists_match eq)
    rw [stable] at r
    exact r

structure Table where
  key : Key

def combine (k : Table) (p : T × T) : Table :=
  let a := k.key p.1
  let b := k.key p.2
  if a = b then k else
    ⟨fun z => let c := k.key z; if c = b then a else c⟩

theorem combine_eq (k : Table) (p : T × T) :
    (combine k p).key = fuse k.key p.1 p.2 := by
  unfold combine fuse
  dsimp only
  split <;> rfl

def batch (ps : Pairs) (k : Table) : Table := ps.foldl combine k

theorem batch_eq (ps : Pairs) (k : Table) : (batch ps k).key = merge ps k.key := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih =>
    change (batch ps (combine k p)).key = _
    rw [ih,combine_eq,merge]

def computed (G : Rules) : Nat → Table
  | 0 => batch (roots G) ⟨id⟩
  | n+1 =>
    let prev := computed G n
    batch (links G prev.key) prev

theorem computed_eq (G : Rules) (n : Nat) : (computed G n).key = stage G n := by
  induction n with
  | zero => exact batch_eq _ _
  | succ n ih =>
    rw [computed,stage]
    simp only [batch_eq,ih]

def same (G : Rules) (x y : T) : Bool :=
  let table := computed G (bank G).length
  decide (table.key x = table.key y)

theorem same_iff : same G x y = true ↔ Local G x y := by
  simp only [same,computed_eq,decide_eq_true_eq]
  exact ⟨stage_sound _ _ _ _,fun p => p _ (saturated G)⟩

theorem same_conv (h : ClosedRules G) (hx : x ∈ bank G) (hy : y ∈ bank G) :
    same G x y = true ↔ conv G x y := same_iff.trans (exact_on_bank h hx hy).symm

def supportedBy (R G : Rules) : Bool :=
  G.all (fun r => allGround [r.lhs,r.rhs] && FiniteMatching.rootMatches R r.lhs r.rhs)

theorem supported_iff : supportedBy R G = true ↔ Support R G := by
  simp only [supportedBy,List.all_eq_true,Bool.and_eq_true,ground_iff,
    FiniteMatching.rootMatches_iff,Support,Used]
  simp [and_assoc]

def presentsB (R G : Rules) : Bool := supportedBy R G && same G (atom 0) (atom 1)

theorem presents_iff : presentsB R G = true ↔ Presents R G := by
  simp only [presentsB,Bool.and_eq_true,supported_iff,Presents]
  exact ⟨fun ⟨s,h⟩ => ⟨s,(same_conv (closed_of_support s) (first _) (second _)).mp h⟩,
    fun ⟨s,h⟩ => ⟨s,(same_conv (closed_of_support s) (first _) (second _)).mpr h⟩⟩

def acceptSupport (R G : Rules) : Bool :=
  FiniteRationalUnification.nonOmegaDecision R &&
  (legalB R && (inert R 0 && (inert R 1 && presentsB R G)))

theorem acceptance : acceptSupport R G = true ↔
    NonOmegaOverlapping R ∧ DistinguishingExtension.Legal R ∧
    NormalForm R (atom 0) ∧ NormalForm R (atom 1) ∧ Presents R G := by
  simp only [acceptSupport,Bool.and_eq_true,FiniteRationalUnification.nonOmegaDecision_true_iff,
    legal_iff,inert_iff,presents_iff]

theorem contradiction (h : acceptSupport R G = true) : ¬ UNconv R := by
  obtain ⟨_,_,n0,n1,s,p⟩ := acceptance.mp h
  have e : conv R (atom 0) (atom 1) := simulate s (fun r m => conv.of_step (.root (s _ m).2.2)) p
  intro u
  have eq := u _ _ n0 n1 e
  cases eq

theorem support_of_path {ts} (p : accepts R ts = true) : ∃ G, acceptSupport R G = true := by
  obtain ⟨n,v,a,b,_⟩ := (accepts_iff ..).mp p
  obtain ⟨G,pr⟩ := from_path p
  exact ⟨G,acceptance.mpr ⟨n,v,a,b,pr⟩⟩

theorem class_iff : (∀ R G, acceptSupport R G = false) ↔
    DistinguishingExtension.AllUnique Nat Nat := by
  constructor
  · intro h
    apply GroundWitnessCheck.all_reject_iff.mp
    intro R ts
    cases q : accepts R ts with
    | false => rfl
    | true =>
      obtain ⟨G,g⟩ := support_of_path q
      rw [h R G] at g
      cases g
  · intro h R G
    cases q : acceptSupport R G with
    | false => rfl
    | true =>
      have e := acceptance.mp q
      exact (contradiction q (h R e.1 e.2.1)).elim

def countAt (G : Rules) (n : Nat) := (classesOf G (computed G n).key).card
def equalAt (G : Rules) (n : Nat) (a b : T) := decide ((computed G n).key a = (computed G n).key b)

end ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages

#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.Key
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.Pairs
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.classesOf
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.fuse
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.fuse_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.merge
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.Sound
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.Good
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.tail_good
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.fuse_sound
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.merged_sound
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.retains
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.identifies
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.fuse_subset
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.merge_subset
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.merge_progress
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.roots
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.good_roots
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.enabled
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.links
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.link_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.args_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.good_links
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.stage
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.stage_sound
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.root_equal
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.link_equal
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.decreases
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.stays
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.stationary
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.stable
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.lists_match
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.saturated
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.Table
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.combine
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.combine_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.batch
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.batch_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.computed
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.computed_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.same
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.same_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.same_conv
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.supportedBy
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.supported_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.presentsB
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.presents_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.acceptSupport
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.acceptance
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.contradiction
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.support_of_path
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.class_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.countAt
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.equalAt
