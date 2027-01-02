/-
Copyright (c) 2027 Moses Rahnama. All rights reserved.
Source-available. The repository license governs use.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.UniqueNormalization.Problem79Counterexample
import ObservationBoundary.Meta.UniqueNormalization.ObserverCallCycle

set_option autoImplicit false

namespace ObservationBoundary.Meta.UniqueNormalization.Problem79

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.BoundaryObserver.ObserverFoundations
open DistinguishingExtension GroundConstantReduction GroundWitnessCheck GroundTraceNesting
open SubtermCongruenceClosure FiniteGroundStages RigidObservations ObserverFusion


/-!
# The five equations and the observer obstruction

The five instances suffice. Conversely every ground presentation for
the two constants uses the seed, both tests and at least two reversed calls.
-/

def p : T := swap zero seed
def q : T := swap seed zero

def leftCall : Entry := ⟨p,test zero q,rfl⟩
def rightCall : Entry := ⟨q,test seed p,rfl⟩
def sameTest : Entry := ⟨test p p,one,rfl⟩
def five : Rules := [seedRule,leftCall,rightCall,sameTest,offRule]

theorem ground_atom (i : Nat) : Ground (atom i) := by
  intro v h
  cases h with | arg m _ => cases m

theorem ground_pair {s t : T} (j : Nat) (gs : Ground s) (gt : Ground t) :
    Ground (.app j [s,t]) :=
  LeastGroundSupport.app_ground (by
    intro a m
    rcases List.mem_cons.mp m with rfl|l
    · exact gs
    · obtain rfl := List.mem_singleton.mp l
      exact gt)

theorem supported : Support system five := by
  have z := ground_atom 0
  have o := ground_atom 1
  have c := ground_atom 4
  have a := ground_pair 3 z c
  have b := ground_pair 3 c z
  intro e he
  simp only [five,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · exact ⟨c,a,seedRule,by simp [system],Term.var,rfl,rfl⟩
  · exact ⟨a,ground_pair 2 z b,swapRule,by simp [system],bind zero seed,rfl,rfl⟩
  · exact ⟨b,ground_pair 2 c a,swapRule,by simp [system],bind seed zero,rfl,rfl⟩
  · exact ⟨ground_pair 2 a a,o,diagRule,by simp [system],bind p p,rfl,rfl⟩
  · exact ⟨ground_pair 2 z o,z,offRule,by simp [system],Term.var,rfl,rfl⟩

theorem seed_p : conv five seed p :=
  GroundSupportShift.mem_eq (a := seedRule) (by simp [five]) (ground_atom 4)
    (ground_pair 3 (ground_atom 0) (ground_atom 4))

theorem equations (r : Entry) (m : r ∈ five) : conv five r.lhs r.rhs :=
  GroundSupportShift.mem_eq m (supported r m).1 (supported r m).2.1

theorem q_one : conv five q one :=
  (equations rightCall (by simp [five])).trans
    ((conv.arg_congr five 2 [] [p] seed_p).trans (equations sameTest (by simp [five])))

theorem p_zero : conv five p zero :=
  (equations leftCall (by simp [five])).trans
    ((conv.arg_congr five 2 [zero] [] q_one).trans (equations offRule (by simp [five])))

theorem seed_equiv : conv five seed zero := seed_p.trans p_zero

theorem flip_equiv : conv five p q :=
  (conv.arg_congr five 3 [] [seed] seed_equiv.symm).trans
    (conv.arg_congr five 3 [seed] [] seed_equiv)

theorem five_equiv : conv five zero one := p_zero.symm.trans (flip_equiv.trans q_one)

theorem check_five : acceptSupport system five = true :=
  acceptance.mpr ⟨nonoverlap,legal,normal_zero,normal_one,supported,five_equiv⟩

/-- Every congruence-valued observation of the five equations loses
the Boolean test separating the two normal constants. -/
theorem observer_failure {Y : Type*} (v : T → Y)
    (rules : ∀ e ∈ five, v e.lhs = v e.rhs)
    (compose : ∀ (i : Nat) (as bs : List T), as.map v = bs.map v →
      v (.app i as) = v (.app i bs)) :
    v zero = v one ∧ ∀ b : T → Bool, DeterminesTarget v b → b zero = b one := by
  have a : v seed = v p := rules seedRule (by simp [five])
  have e : v q = v one :=
    (rules rightCall (by simp [five])).trans
      ((compose 2 [seed,p] [p,p] (by simp only [List.map_cons,a])).trans
        (rules sameTest (by simp [five])))
  have d : v p = v zero :=
    (rules leftCall (by simp [five])).trans
      ((compose 2 [zero,q] [zero,one] (by simp only [List.map_cons,e])).trans
        (rules offRule (by simp [five])))
  have u : v seed = v zero := a.trans d
  have same : v p = v q := compose 3 [zero,seed] [seed,zero] (by simp only [List.map_cons,u])
  have eq := d.symm.trans (same.trans e)
  exact ⟨eq,(kernel_eq_determined_tests_agreement v zero one).mp eq⟩

/-- The two calls agree on the ordered pair of child records before
identifying the normal constants. -/
theorem reversal_loss {k : Key} (u : k seed = k zero) (d : k p = k zero) (e : k q = k one)
    (sep : k zero ≠ k one) : LostTest five k := by
  apply lost_iff_split.mpr
  have l := (sides (G := five) (r := leftCall) (by simp [five])).1
  have r := (sides (G := five) (r := rightCall) (by simp [five])).1
  refine ⟨p,q,l,r,?_,fun eq => sep (d.symm.trans (eq.trans e))⟩
  simp only [p,q,swap,shape,List.map_cons,List.map_nil,u]

variable {G : Rules}

/-- A three-point separating algebra for the subsystem omitting the seed. -/
def tableD (x y : Fin 3) : Fin 3 :=
  ![![1,0,2],![1,1,1],![0,0,1]] x y

def tableF (x y : Fin 3) : Fin 3 :=
  ![![2,0,1],![1,1,1],![0,0,0]] x y

def interp : SymbolInterp Nat (Fin 3) where
  op
    | 1, [] => 1
    | 2, [x,y] => tableD x y
    | 3, [x,y] => tableF x y
    | _, _ => 0

theorem table_laws :
    (∀ x, tableD x x = 1) ∧ tableD 0 1 = 0 ∧
      ∀ x y, tableF x y = tableD x (tableF y x) := by decide

theorem needs_seed (h : GroundSupportShift.Presents system G) : seedRule ∈ G := by
  by_contra noSeed
  have ok : interp.RulesHold G := by
    intro t ht ρ
    obtain ⟨r,m,σ,l,u⟩ := (h.1 t ht).2.2
    rw [l,u,SymbolInterp.eval_apply,SymbolInterp.eval_apply]
    simp only [system,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact table_laws.1 (interp.eval ρ (σ 0))
    · exact table_laws.2.1
    · exact table_laws.2.2 (interp.eval ρ (σ 0)) (interp.eval ρ (σ 1))
    · have teq : t = seedRule := by
        cases t
        simp only [seedRule,seed,atom,swap,zero,Subst.apply_app,
          Subst.applyList_eq_map,List.map_nil,List.map_cons] at l u ⊢
        subst_vars
        rfl
      exact (noSeed (teq ▸ ht)).elim
  have neq : (0 : Fin 3) ≠ 1 := by decide
  exact neq (SymbolInterp.eval_eq_of_conv ok h.2 (fun _ => 0))

theorem repeated_swap (h : GroundSupportShift.Presents system G) :
    ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧
      (∃ s t, a.rhs = test s t) ∧ (∃ s t, b.rhs = test s t) := by
  have hit := acceptance.mpr ⟨nonoverlap,legal,normal_zero,normal_one,h⟩
  obtain ⟨s,t,rs,rt,_,loc,diff⟩ := RigidConsistentProjection.obstruction_clash_only hit
  have bad : ¬ RigidObservations.Consistent system G (stage G (bank G).length) := by
    intro good
    apply diff
    rw [RigidConsistentProjection.obs_eq_shape,RigidConsistentProjection.obs_eq_shape]
    exact good s t rs rt (loc _ (saturated G))
  obtain ⟨k,n,m⟩ := smallest h.1 nonoverlap legal
  obtain ⟨x,y,f⟩ := lost_iff_split.mp (loss m.1 bad)
  obtain ⟨a,b,r,σ,τ,ax,bx,ab,hr,_,l,_,u,-⟩ := common_rule h.1 nonoverlap m f
  have ng : ¬ Ground r.rhs := by
    intro ground
    rw [fixed _ _ ground] at l u
    exact f.2.2.2 (ax.2.2.1.trans ((congrArg k (l.trans u.symm)).trans bx.2.2.1.symm))
  refine ⟨a,ax.1,b,bx.1,ab,?_⟩
  simp only [system,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact (ng (ground_atom 1)).elim
  · exact (ng (ground_atom 0)).elim
  · exact ⟨⟨σ 0,swap (σ 1) (σ 0),l⟩,⟨τ 0,swap (τ 1) (τ 0),u⟩⟩
  · exact (ng (ground_pair 3 (ground_atom 0) (ground_atom 4))).elim

theorem min_length (h : GroundSupportShift.Presents system G) : 5 ≤ G.length := by
  obtain ⟨a,ha,b,hb,ab,⟨i,j,ea⟩,⟨l,m,eb⟩⟩ := repeated_swap h
  obtain ⟨u,hu,eu⟩ := LeastGroundSupport.endpoint h.1 0 normal_zero distinct h.2
  obtain ⟨v,hv,ev⟩ := LeastGroundSupport.endpoint h.1 1 normal_one (Ne.symm distinct) h.2.symm
  have hc := needs_seed h
  let W : Finset Problem79.Entry := {a,b,u,v,seedRule}
  have incl : W ⊆ G.toFinset := by
    intro t mt
    apply List.mem_toFinset.mpr
    simp only [W,Finset.mem_insert,Finset.mem_singleton] at mt
    rcases mt with rfl|rfl|rfl|rfl|rfl <;> assumption
  have au : a ≠ u := fun e => by subst u; rw [ea] at eu; cases eu
  have av : a ≠ v := fun e => by subst v; rw [ea] at ev; cases ev
  have ac : a ≠ seedRule := fun e => by subst a; cases ea
  have bu : b ≠ u := fun e => by subst u; rw [eb] at eu; cases eu
  have bv : b ≠ v := fun e => by subst v; rw [eb] at ev; cases ev
  have bc : b ≠ seedRule := fun e => by subst b; cases eb
  have uv : u ≠ v := fun e => by subst u; rw [ev] at eu; cases eu
  have uc : u ≠ seedRule := fun e => by subst u; cases eu
  have vc : v ≠ seedRule := fun e => by subst v; cases ev
  have size : W.card = 5 := by simp [W,ab,au,av,ac,bu,bv,bc,uv,uc,vc]
  rw [← size]
  exact (Finset.card_le_card incl).trans (List.toFinset_card_le G)

theorem least_five : GroundSupportShift.Least system five :=
  ⟨⟨supported,five_equiv⟩,fun _ h => min_length h⟩

end ObservationBoundary.Meta.UniqueNormalization.Problem79
