/-!
# Surjective pairing is not conservative over every lambda theory

The terms are the untyped lambda terms with de Bruijn indices and constants.

* Part 1. `T` is the lambda theory of the trace law `Ω (g ∘ f) = Ω (f ∘ g)`, and `TSP` adds
  surjective pairing for the constants `0`, `1`, `2`. The theorem `not_conservative` states that
  `TSP` proves `Ω I = Ω r` and `T` does not.
* Part 2. The theorem `criterion` states that a system of equations for a new constant is
  conservative over every lambda theory exactly if it has a solution by terms. The theorem
  `not_conservative_rec` gives a second theory over which surjective pairing is not conservative.
* Part 3. The theorem `CombLogic.not_conservative` treats Combinatory Logic.
-/

namespace Pairing

/-- Untyped lambda terms with de Bruijn indices and constants. -/
inductive Tm where
  | var : Nat → Tm
  | con : Nat → Tm
  | app : Tm → Tm → Tm
  | lam : Tm → Tm

open Tm

/-! ## Closures and confluence -/

/-- The reflexive and transitive closure of a relation. -/
inductive Star {α : Type} (r : α → α → Prop) (a : α) : α → Prop
  | refl : Star r a a
  | tail {b c : α} : Star r a b → r b c → Star r a c

theorem Star.single {α : Type} {r : α → α → Prop} {a b : α} (h : r a b) : Star r a b :=
  .tail .refl h

theorem Star.trans {α : Type} {r : α → α → Prop} {a b c : α} (h : Star r a b) (k : Star r b c) :
    Star r a c := by
  induction k with
  | refl => exact h
  | tail _ s ih => exact ih.tail s

theorem Star.strip {α : Type} {r : α → α → Prop}
    (dia : ∀ x y z, r x y → r x z → ∃ u, r y u ∧ r z u) {a b c : α}
    (h : r a b) (k : Star r a c) : ∃ u, Star r b u ∧ r c u := by
  induction k with
  | refl => exact ⟨b, .refl, h⟩
  | tail _ s ih =>
    obtain ⟨u, h1, h2⟩ := ih
    obtain ⟨v, h3, h4⟩ := dia _ _ _ h2 s
    exact ⟨v, h1.tail h3, h4⟩

theorem Star.confluent {α : Type} {r : α → α → Prop}
    (dia : ∀ x y z, r x y → r x z → ∃ u, r y u ∧ r z u) {a b c : α}
    (h : Star r a b) (k : Star r a c) : ∃ u, Star r b u ∧ Star r c u := by
  induction h with
  | refl => exact ⟨c, k, .refl⟩
  | tail _ s ih =>
    obtain ⟨u, h1, h2⟩ := ih
    obtain ⟨v, h3, h4⟩ := Star.strip dia s h1
    exact ⟨v, h3, h2.tail h4⟩

/-! ## Renaming and substitution -/

/-- A renaming under one binder. -/
def upr (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Renaming of the free variables. -/
def ren : (Nat → Nat) → Tm → Tm
  | ρ, var n => var (ρ n)
  | _, con c => con c
  | ρ, app a b => app (ren ρ a) (ren ρ b)
  | ρ, lam a => lam (ren (upr ρ) a)

/-- A substitution under one binder. -/
def ups (σ : Nat → Tm) : Nat → Tm
  | 0 => var 0
  | n + 1 => ren Nat.succ (σ n)

/-- Simultaneous substitution. -/
def sub : (Nat → Tm) → Tm → Tm
  | σ, var n => σ n
  | _, con c => con c
  | σ, app a b => app (sub σ a) (sub σ b)
  | σ, lam a => lam (sub (ups σ) a)

/-- The substitution that puts `b` for the index `0`. -/
def one (b : Tm) : Nat → Tm
  | 0 => b
  | n + 1 => var n

/-- The body `a` of an abstraction at the argument `b`. -/
def inst (a b : Tm) : Tm := sub (one b) a

theorem ren_ext {ρ τ : Nat → Nat} (h : ∀ n, ρ n = τ n) (a : Tm) : ren ρ a = ren τ a := by
  have e : ρ = τ := funext h
  rw [e]

theorem sub_ext {σ τ : Nat → Tm} (h : ∀ n, σ n = τ n) (a : Tm) : sub σ a = sub τ a := by
  have e : σ = τ := funext h
  rw [e]

theorem ren_ren (ρ τ : Nat → Nat) (a : Tm) : ren τ (ren ρ a) = ren (fun n => τ (ρ n)) a := by
  induction a generalizing ρ τ with
  | var n => rfl
  | con c => rfl
  | app a b iha ihb => simp [ren, iha, ihb]
  | lam a ih =>
    simp only [ren, ih]
    congr 1
    exact ren_ext (fun n => by cases n <;> rfl) a

theorem sub_ren (ρ : Nat → Nat) (σ : Nat → Tm) (a : Tm) :
    sub σ (ren ρ a) = sub (fun n => σ (ρ n)) a := by
  induction a generalizing ρ σ with
  | var n => rfl
  | con c => rfl
  | app a b iha ihb => simp [ren, sub, iha, ihb]
  | lam a ih =>
    simp only [ren, sub, ih]
    congr 1
    exact sub_ext (fun n => by cases n <;> rfl) a

theorem ren_sub (σ : Nat → Tm) (ρ : Nat → Nat) (a : Tm) :
    ren ρ (sub σ a) = sub (fun n => ren ρ (σ n)) a := by
  induction a generalizing σ ρ with
  | var n => rfl
  | con c => rfl
  | app a b iha ihb => simp [ren, sub, iha, ihb]
  | lam a ih =>
    simp only [ren, sub, ih]
    congr 1
    refine sub_ext (fun n => ?_) a
    cases n with
    | zero => rfl
    | succ n => simp only [ups, ren_ren]; exact ren_ext (fun _ => rfl) _

theorem sub_sub (σ τ : Nat → Tm) (a : Tm) :
    sub τ (sub σ a) = sub (fun n => sub τ (σ n)) a := by
  induction a generalizing σ τ with
  | var n => rfl
  | con c => rfl
  | app a b iha ihb => simp [sub, iha, ihb]
  | lam a ih =>
    simp only [sub, ih]
    congr 1
    refine sub_ext (fun n => ?_) a
    cases n with
    | zero => rfl
    | succ n => simp only [ups, sub_ren, ren_sub]

theorem sub_var (a : Tm) : sub var a = a := by
  induction a with
  | var n => rfl
  | con c => rfl
  | app a b iha ihb => simp [sub, iha, ihb]
  | lam a ih =>
    have e : ups var = var := funext (fun n => by cases n <;> rfl)
    simp [sub, e, ih]

theorem ren_eq_sub (ρ : Nat → Nat) (a : Tm) : ren ρ a = sub (fun n => var (ρ n)) a := by
  have h := ren_sub var ρ a
  rw [sub_var] at h
  exact h

/-- A shifted term does not see a substitution for the index `0`. -/
theorem inst_shift (a b : Tm) : sub (one b) (ren Nat.succ a) = a := by
  rw [sub_ren]
  exact (sub_ext (fun _ => rfl) a).trans (sub_var a)

theorem sub_shift (σ : Nat → Tm) (a : Tm) :
    sub (ups σ) (ren Nat.succ a) = ren Nat.succ (sub σ a) := by
  rw [sub_ren, ren_sub]
  exact sub_ext (fun _ => rfl) a

theorem sub_inst (σ : Nat → Tm) (a b : Tm) :
    sub σ (inst a b) = inst (sub (ups σ) a) (sub σ b) := by
  unfold inst
  rw [sub_sub, sub_sub]
  refine sub_ext (fun n => ?_) a
  cases n with
  | zero => rfl
  | succ n => exact (inst_shift (σ n) (sub σ b)).symm

theorem ren_inst (ρ : Nat → Nat) (a b : Tm) :
    ren ρ (inst a b) = inst (ren (upr ρ) a) (ren ρ b) := by
  unfold inst
  rw [ren_sub, sub_ren]
  refine sub_ext (fun n => ?_) a
  cases n <;> rfl

/-! ## Reduction and the Church-Rosser theorem -/

/-- One step of beta reduction in any context. -/
inductive Step : Tm → Tm → Prop
  | beta (a b : Tm) : Step (app (lam a) b) (inst a b)
  | left {a a' : Tm} (b : Tm) : Step a a' → Step (app a b) (app a' b)
  | right (a : Tm) {b b' : Tm} : Step b b' → Step (app a b) (app a b')
  | lam {a a' : Tm} : Step a a' → Step (lam a) (lam a')

/-- Reduction in any number of steps. -/
abbrev Red : Tm → Tm → Prop := Star Step

theorem Red.left {a a' : Tm} (b : Tm) (h : Red a a') : Red (app a b) (app a' b) := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (.left b s)

theorem Red.right (a : Tm) {b b' : Tm} (h : Red b b') : Red (app a b) (app a b') := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (.right a s)

theorem Red.app {a a' b b' : Tm} (h : Red a a') (k : Red b b') : Red (app a b) (app a' b') :=
  (Red.left b h).trans (Red.right a' k)

theorem Red.lam {a a' : Tm} (h : Red a a') : Red (lam a) (lam a') := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (.lam s)

/-- Parallel reduction. -/
inductive Par : Tm → Tm → Prop
  | var (n : Nat) : Par (var n) (var n)
  | con (c : Nat) : Par (con c) (con c)
  | app {a a' b b' : Tm} : Par a a' → Par b b' → Par (app a b) (app a' b')
  | lam {a a' : Tm} : Par a a' → Par (lam a) (lam a')
  | beta {a a' b b' : Tm} : Par a a' → Par b b' → Par (app (lam a) b) (inst a' b')

theorem Par.refl (a : Tm) : Par a a := by
  induction a with
  | var n => exact .var n
  | con c => exact .con c
  | app a b iha ihb => exact .app iha ihb
  | lam a ih => exact .lam ih

theorem Par.of_step {a b : Tm} (h : Step a b) : Par a b := by
  induction h with
  | beta a b => exact .beta (.refl a) (.refl b)
  | left b _ ih => exact .app ih (.refl b)
  | right a _ ih => exact .app (.refl a) ih
  | lam _ ih => exact .lam ih

theorem Par.to_red {a b : Tm} (h : Par a b) : Red a b := by
  induction h with
  | var n => exact .refl
  | con c => exact .refl
  | app _ _ iha ihb => exact Red.app iha ihb
  | lam _ ih => exact Red.lam ih
  | beta _ _ iha ihb => exact (Red.app (Red.lam iha) ihb).tail (.beta _ _)

theorem Par.ren {a b : Tm} (h : Par a b) (ρ : Nat → Nat) :
    Par (Pairing.ren ρ a) (Pairing.ren ρ b) := by
  induction h generalizing ρ with
  | var n => exact .var _
  | con c => exact .con c
  | app _ _ iha ihb => exact .app (iha ρ) (ihb ρ)
  | lam _ ih => exact .lam (ih _)
  | beta _ _ iha ihb => rw [ren_inst]; exact .beta (iha _) (ihb ρ)

theorem Par.ups {σ τ : Nat → Tm} (h : ∀ n, Par (σ n) (τ n)) (n : Nat) :
    Par (Pairing.ups σ n) (Pairing.ups τ n) := by
  cases n with
  | zero => exact .var 0
  | succ n => exact (h n).ren _

theorem Par.sub {a b : Tm} (h : Par a b) {σ τ : Nat → Tm} (k : ∀ n, Par (σ n) (τ n)) :
    Par (Pairing.sub σ a) (Pairing.sub τ b) := by
  induction h generalizing σ τ with
  | var n => exact k n
  | con c => exact .con c
  | app _ _ iha ihb => exact .app (iha k) (ihb k)
  | lam _ ih => exact .lam (ih (Par.ups k))
  | beta _ _ iha ihb => rw [sub_inst]; exact .beta (iha (Par.ups k)) (ihb k)

theorem Par.inst {a a' b b' : Tm} (h : Par a a') (k : Par b b') :
    Par (Pairing.inst a b) (Pairing.inst a' b') :=
  h.sub (fun n => by cases n with
    | zero => exact k
    | succ n => exact .var n)

/-- The complete development of a term. -/
def dev : Tm → Tm
  | var n => var n
  | con c => con c
  | lam a => lam (dev a)
  | app (lam a) b => inst (dev a) (dev b)
  | app (var n) b => app (var n) (dev b)
  | app (con c) b => app (con c) (dev b)
  | app (app a c) b => app (dev (app a c)) (dev b)

theorem Par.dev {a b : Tm} (h : Par a b) : Par b (Pairing.dev a) := by
  induction h with
  | var n => exact .var n
  | con c => exact .con c
  | lam _ ih => simpa [Pairing.dev] using Par.lam ih
  | beta _ _ iha ihb => simpa [Pairing.dev] using iha.inst ihb
  | @app a a' b b' ha hb iha ihb =>
    cases a with
    | var n => simpa [Pairing.dev] using Par.app iha ihb
    | con c => simpa [Pairing.dev] using Par.app iha ihb
    | app c d => simpa [Pairing.dev] using Par.app iha ihb
    | lam c =>
      cases ha with
      | lam hc =>
        simp only [Pairing.dev] at iha ⊢
        cases iha with
        | lam hd => exact .beta hd ihb

theorem red_iff_par {a b : Tm} : Red a b ↔ Star Par a b := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ s ih => exact ih.tail (.of_step s)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ s ih => exact ih.trans s.to_red

/-- The Church-Rosser theorem. -/
theorem church_rosser {a b c : Tm} (h : Red a b) (k : Red a c) : ∃ d, Red b d ∧ Red c d := by
  obtain ⟨d, hb, hc⟩ := Star.confluent (r := Par)
    (fun x _ _ hy hz => ⟨dev x, hy.dev, hz.dev⟩) (red_iff_par.mp h) (red_iff_par.mp k)
  exact ⟨d, red_iff_par.mpr hb, red_iff_par.mpr hc⟩

/-! ## The two theories -/

/-- `λx. x x` -/
def w : Tm := lam (app (var 0) (var 0))
/-- `Ω` -/
def Om : Tm := app w w
/-- `λx. x` -/
def I : Tm := lam (var 0)
/-- `λx y. x` -/
def K : Tm := lam (lam (var 1))
/-- `λx y. y` -/
def Ks : Tm := lam (lam (var 0))
/-- The composition `λx. g (f x)`. -/
def comp (g f : Tm) : Tm := lam (app (ren Nat.succ g) (app (ren Nat.succ f) (var 0)))
/-- The Church pair `λz. z a b`. -/
def pair (a b : Tm) : Tm := lam (app (app (var 0) (ren Nat.succ a)) (ren Nat.succ b))
/-- The term `λx. λz. z (x K) (x Ks)`. -/
def r : Tm := lam (pair (app (var 0) K) (app (var 0) Ks))

/-- The lambda theory generated by a set of equations. -/
inductive Thy (Ax : Tm → Tm → Prop) : Tm → Tm → Prop
  | ax {a b : Tm} : Ax a b → Thy Ax a b
  | beta (a b : Tm) : Thy Ax (app (lam a) b) (inst a b)
  | refl (a : Tm) : Thy Ax a a
  | symm {a b : Tm} : Thy Ax a b → Thy Ax b a
  | trans {a b c : Tm} : Thy Ax a b → Thy Ax b c → Thy Ax a c
  | app {a a' b b' : Tm} : Thy Ax a a' → Thy Ax b b' → Thy Ax (app a b) (app a' b')
  | lam {a a' : Tm} : Thy Ax a a' → Thy Ax (lam a) (lam a')

/-- The trace law, for all terms `f` and `g`. -/
inductive Trace : Tm → Tm → Prop
  | mk (f g : Tm) : Trace (app Om (comp g f)) (app Om (comp f g))

/-- Surjective pairing for the constants `0` (pair), `1` and `2` (projections). -/
inductive SP : Tm → Tm → Prop
  | fst (x y : Tm) : SP (app (con 1) (app (app (con 0) x) y)) x
  | snd (x y : Tm) : SP (app (con 2) (app (app (con 0) x) y)) y
  | sur (x : Tm) : SP (app (app (con 0) (app (con 1) x)) (app (con 2) x)) x

/-- The theory of the trace law. -/
abbrev T : Tm → Tm → Prop := Thy Trace
/-- The theory of the trace law with surjective pairing. -/
abbrev TSP : Tm → Tm → Prop := Thy (fun a b => Trace a b ∨ SP a b)

theorem Thy.of_step {Ax : Tm → Tm → Prop} {a b : Tm} (h : Step a b) : Thy Ax a b := by
  induction h with
  | beta a b => exact .beta a b
  | left b _ ih => exact .app ih (.refl b)
  | right a _ ih => exact .app (.refl a) ih
  | lam _ ih => exact .lam ih

theorem Thy.of_red {Ax : Tm → Tm → Prop} {a b : Tm} (h : Red a b) : Thy Ax a b := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact ih.trans (.of_step s)

theorem comp_app {Ax : Tm → Tm → Prop} (g f u : Tm) :
    Thy Ax (app (comp g f) u) (app g (app f u)) := by
  have h := Thy.beta (Ax := Ax) (app (ren Nat.succ g) (app (ren Nat.succ f) (var 0))) u
  simpa [inst, sub, inst_shift, one] using h

theorem pair_app {Ax : Tm → Tm → Prop} (a b u : Tm) :
    Thy Ax (app (pair a b) u) (app (app u a) b) := by
  have h := Thy.beta (Ax := Ax) (app (app (var 0) (ren Nat.succ a)) (ren Nat.succ b)) u
  simpa [inst, sub, inst_shift, one] using h

theorem I_app {Ax : Tm → Tm → Prop} (u : Tm) : Thy Ax (app I u) u := by
  simpa [inst, sub, one] using Thy.beta (Ax := Ax) (var 0) u

theorem K_app {Ax : Tm → Tm → Prop} (a b : Tm) : Thy Ax (app (app K a) b) a := by
  have h := Thy.beta (Ax := Ax) (lam (var 1)) a
  have k := Thy.beta (Ax := Ax) (ren Nat.succ a) b
  have e : inst (lam (var 1)) a = lam (ren Nat.succ a) := by simp [inst, sub, ups, one]
  rw [e] at h
  have e' : inst (ren Nat.succ a) b = a := inst_shift a b
  rw [e'] at k
  exact (Thy.app h (.refl b)).trans k

theorem Ks_app {Ax : Tm → Tm → Prop} (a b : Tm) : Thy Ax (app (app Ks a) b) b := by
  have h := Thy.beta (Ax := Ax) (lam (var 0)) a
  have e : inst (lam (var 0)) a = lam (var 0) := by simp [inst, sub, ups]
  rw [e] at h
  exact (Thy.app h (.refl b)).trans (I_app b)

theorem sub_K (σ : Nat → Tm) : sub σ K = K := rfl
theorem sub_Ks (σ : Nat → Tm) : sub σ Ks = Ks := rfl
theorem ren_K (ρ : Nat → Nat) : ren ρ K = K := rfl
theorem ren_Ks (ρ : Nat → Nat) : ren ρ Ks = Ks := rfl

theorem r_app {Ax : Tm → Tm → Prop} (u : Tm) :
    Thy Ax (app r u) (pair (app u K) (app u Ks)) := by
  have h := Thy.beta (Ax := Ax) (pair (app (var 0) K) (app (var 0) Ks)) u
  have e : inst (pair (app (var 0) K) (app (var 0) Ks)) u = pair (app u K) (app u Ks) := by
    simp [inst, pair, sub, ren, ups, one, ren_K, ren_Ks, sub_K, sub_Ks]
  rw [e] at h
  exact h

theorem pair_congr {Ax : Tm → Tm → Prop} {a a' b b' : Tm}
    (ha : Thy Ax (ren Nat.succ a) (ren Nat.succ a')) (hb : Thy Ax (ren Nat.succ b) (ren Nat.succ b')) :
    Thy Ax (pair a b) (pair a' b') :=
  .lam (.app (.app (.refl _) ha) hb)

/-! ## Surjective pairing proves the equation -/

/-- `λx. [D₁ x, D₂ x]` -/
def fD : Tm := lam (pair (app (con 1) (var 0)) (app (con 2) (var 0)))
/-- `λp. D (p K) (p Ks)` -/
def gD : Tm := lam (app (app (con 0) (app (var 0) K)) (app (var 0) Ks))

theorem fD_app {Ax : Tm → Tm → Prop} (u : Tm) :
    Thy Ax (app fD u) (pair (app (con 1) u) (app (con 2) u)) := by
  have h := Thy.beta (Ax := Ax) (pair (app (con 1) (var 0)) (app (con 2) (var 0))) u
  simpa [inst, pair, sub, ren, ups, one] using h

theorem gD_app {Ax : Tm → Tm → Prop} (u : Tm) :
    Thy Ax (app gD u) (app (app (con 0) (app u K)) (app u Ks)) := by
  have h := Thy.beta (Ax := Ax) (app (app (con 0) (app (var 0) K)) (app (var 0) Ks)) u
  simpa [inst, sub, one, sub_K, sub_Ks] using h

theorem gf_eq : TSP (comp gD fD) I := by
  refine .lam ?_
  have hg : ren Nat.succ gD = gD := rfl
  have hf : ren Nat.succ fD = fD := rfl
  rw [hg, hf]
  have h1 : TSP (app fD (var 0)) (pair (app (con 1) (var 0)) (app (con 2) (var 0))) := fD_app _
  refine (Thy.app (.refl gD) h1).trans ((gD_app _).trans ?_)
  have h2 : TSP (app (pair (app (con 1) (var 0)) (app (con 2) (var 0))) K) (app (con 1) (var 0)) :=
    (pair_app _ _ _).trans (K_app _ _)
  have h3 : TSP (app (pair (app (con 1) (var 0)) (app (con 2) (var 0))) Ks) (app (con 2) (var 0)) :=
    (pair_app _ _ _).trans (Ks_app _ _)
  exact (Thy.app (.app (.refl _) h2) h3).trans (.ax (.inr (.sur _)))

theorem fg_eq : TSP (comp fD gD) r := by
  refine .lam ?_
  have hg : ren Nat.succ gD = gD := rfl
  have hf : ren Nat.succ fD = fD := rfl
  rw [hg, hf]
  refine (fD_app _).trans ?_
  have h1 : ∀ x : Tm, TSP (app gD x) (app (app (con 0) (app x K)) (app x Ks)) := fun x => gD_app x
  refine pair_congr ?_ ?_
  · exact (Thy.app (.refl (con 1)) (h1 (var 1))).trans (.ax (.inr (.fst _ _)))
  · exact (Thy.app (.refl (con 2)) (h1 (var 1))).trans (.ax (.inr (.snd _ _)))

theorem tsp_proves : TSP (app Om I) (app Om r) :=
  ((Thy.app (.refl Om) gf_eq).symm.trans (.ax (.inl (.mk fD gD)))).trans (.app (.refl Om) fg_eq)

/-! ## Conjugation and alikeness -/

theorem comp_sub (σ : Nat → Tm) (g f : Tm) : sub σ (comp g f) = comp (sub σ g) (sub σ f) := by
  simp [comp, sub, sub_shift, ups]

theorem Om_sub (σ : Nat → Tm) : sub σ Om = Om := rfl

theorem T.sub {a b : Tm} (h : T a b) (σ : Nat → Tm) : T (Pairing.sub σ a) (Pairing.sub σ b) := by
  induction h generalizing σ with
  | ax h =>
    cases h with
    | mk f g =>
      have e : ∀ x y : Tm, Pairing.sub σ (Tm.app Om (comp x y)) =
          Tm.app Om (comp (Pairing.sub σ x) (Pairing.sub σ y)) := by
        intro x y
        rw [← comp_sub]; rfl
      rw [e, e]
      exact .ax (.mk _ _)
  | beta a b => rw [sub_inst]; exact .beta _ _
  | refl a => exact .refl _
  | symm _ ih => exact (ih σ).symm
  | trans _ _ iha ihb => exact (iha σ).trans (ihb σ)
  | app _ _ iha ihb => exact .app (iha σ) (ihb σ)
  | lam _ ih => exact .lam (ih _)

theorem T.ren {a b : Tm} (h : T a b) (ρ : Nat → Nat) : T (Pairing.ren ρ a) (Pairing.ren ρ b) := by
  rw [ren_eq_sub, ren_eq_sub]; exact T.sub h _

theorem T.sub_congr (a : Tm) {σ τ : Nat → Tm} (h : ∀ n, T (σ n) (τ n)) :
    T (Pairing.sub σ a) (Pairing.sub τ a) := by
  induction a generalizing σ τ with
  | var n => exact h n
  | con c => exact .refl _
  | app a b iha ihb => exact .app (iha h) (ihb h)
  | lam a ih =>
    refine .lam (ih (fun n => ?_))
    cases n with
    | zero => exact .refl _
    | succ n => exact T.ren (h n) _

/-- Conjugation, generated by equality in `T` and the exchange of two factors. -/
inductive Cj : Tm → Tm → Prop
  | thy {a b : Tm} : T a b → Cj a b
  | swap (f g : Tm) : Cj (comp g f) (comp f g)
  | symm {a b : Tm} : Cj a b → Cj b a
  | trans {a b c : Tm} : Cj a b → Cj b c → Cj a c

theorem Cj.sub {a b : Tm} (h : Cj a b) (σ : Nat → Tm) : Cj (Pairing.sub σ a) (Pairing.sub σ b) := by
  induction h with
  | thy h => exact .thy (T.sub h σ)
  | swap f g => rw [comp_sub, comp_sub]; exact .swap _ _
  | symm _ ih => exact ih.symm
  | trans _ _ iha ihb => exact iha.trans ihb

theorem Cj.to_T {a b : Tm} (h : Cj a b) : T (app Om a) (app Om b) := by
  induction h with
  | thy h => exact .app (.refl _) h
  | swap f g => exact .ax (.mk f g)
  | symm _ ih => exact ih.symm
  | trans _ _ iha ihb => exact iha.trans ihb

/-- Terms that agree except for conjugate arguments of `Ω`. -/
inductive Al : Tm → Tm → Prop
  | var (n : Nat) : Al (var n) (var n)
  | con (c : Nat) : Al (con c) (con c)
  | app {a a' b b' : Tm} : Al a a' → Al b b' → Al (app a b) (app a' b')
  | lam {a a' : Tm} : Al a a' → Al (lam a) (lam a')
  | om {a b : Tm} : Cj a b → Al (app Om a) (app Om b)

theorem Al.refl (a : Tm) : Al a a := by
  induction a with
  | var n => exact .var n
  | con c => exact .con c
  | app a b iha ihb => exact .app iha ihb
  | lam a ih => exact .lam ih

theorem Al.symm {a b : Tm} (h : Al a b) : Al b a := by
  induction h with
  | var n => exact .var n
  | con c => exact .con c
  | app _ _ iha ihb => exact .app iha ihb
  | lam _ ih => exact .lam ih
  | om h => exact .om h.symm

theorem Al.to_T {a b : Tm} (h : Al a b) : T a b := by
  induction h with
  | var n => exact .refl _
  | con c => exact .refl _
  | app _ _ iha ihb => exact .app iha ihb
  | lam _ ih => exact .lam ih
  | om h => exact h.to_T

theorem al_w {b : Tm} (h : Al w b) : b = w := by
  cases h with
  | lam h =>
    cases h with
    | app h k => cases h; cases k; rfl

theorem al_Om {b : Tm} (h : Al Om b) : b = Om := by
  generalize e : Om = a at h
  cases h with
  | var n => cases e
  | con c => cases e
  | lam _ => cases e
  | app h k =>
    cases e
    rw [al_w h, al_w k]
  | om h => cases e

theorem Al.trans {a b c : Tm} (h : Al a b) (k : Al b c) : Al a c := by
  induction h generalizing c with
  | var n => exact k
  | con c => exact k
  | lam _ ih =>
    cases k with
    | lam k => exact .lam (ih k)
  | @app a a' b b' h1 h2 iha ihb =>
    generalize e : Tm.app a' b' = x at k
    cases k with
    | var n => cases e
    | con c => cases e
    | lam _ => cases e
    | app k1 k2 => cases e; exact .app (iha k1) (ihb k2)
    | om k =>
      cases e
      have e1 := al_Om h1.symm
      subst e1
      exact .om ((Cj.thy h2.to_T).trans k)
  | @om a b h =>
    generalize e : Tm.app Om b = x at k
    cases k with
    | var n => cases e
    | con c => cases e
    | lam _ => cases e
    | app k1 k2 =>
      injection e with e1 e2
      subst e1 e2
      rw [al_Om k1]
      exact .om (h.trans (.thy k2.to_T))
    | om k =>
      injection e with e1 e2
      subst e2
      exact .om (h.trans k)

theorem Al.ren {a b : Tm} (h : Al a b) (ρ : Nat → Nat) : Al (Pairing.ren ρ a) (Pairing.ren ρ b) := by
  induction h generalizing ρ with
  | var n => exact .var _
  | con c => exact .con c
  | app _ _ iha ihb => exact .app (iha ρ) (ihb ρ)
  | lam _ ih => exact .lam (ih _)
  | om h =>
    have k := h.sub (fun n => Tm.var (ρ n))
    rw [← ren_eq_sub, ← ren_eq_sub] at k
    exact .om k

theorem Al.sub {a b : Tm} (h : Al a b) {σ τ : Nat → Tm} (k : ∀ n, Al (σ n) (τ n)) :
    Al (Pairing.sub σ a) (Pairing.sub τ b) := by
  induction h generalizing σ τ with
  | var n => exact k n
  | con c => exact .con c
  | app _ _ iha ihb => exact .app (iha k) (ihb k)
  | lam _ ih =>
    refine .lam (ih (fun n => ?_))
    cases n with
    | zero => exact .var 0
    | succ n => exact (k n).ren _
  | @om a b h => exact .om ((h.sub σ).trans (.thy (T.sub_congr b (fun n => (k n).to_T))))

theorem Al.inst {a a' b b' : Tm} (h : Al a a') (k : Al b b') :
    Al (Pairing.inst a b) (Pairing.inst a' b') :=
  h.sub (fun n => by cases n with
    | zero => exact k
    | succ n => exact .var n)

theorem step_w {s : Tm} (h : Step w s) : False := by
  cases h with
  | lam h =>
    cases h with
    | left _ h => cases h
    | right _ h => cases h

theorem step_Om {s : Tm} (h : Step Om s) : s = Om := by
  generalize e : Om = a at h
  cases h with
  | beta a b => cases e; rfl
  | left b h => cases e; exact (step_w h).elim
  | right a h => cases e; exact (step_w h).elim
  | lam h => cases e

/-- A step on one side of an alike pair is answered on the other side. -/
theorem Al.step {p q s : Tm} (h : Al p q) (k : Step q s) : ∃ p', Red p p' ∧ Al p' s := by
  induction h generalizing s with
  | var n => cases k
  | con c => cases k
  | lam _ ih =>
    cases k with
    | lam k =>
      obtain ⟨p', hp, ha⟩ := ih k
      exact ⟨_, Red.lam hp, .lam ha⟩
  | @app a a' b b' h1 h2 iha ihb =>
    cases k with
    | beta c d =>
      cases h1 with
      | lam h1 => exact ⟨_, .single (.beta _ _), h1.inst h2⟩
    | left _ k =>
      obtain ⟨p', hp, ha⟩ := iha k
      exact ⟨_, Red.left _ hp, .app ha h2⟩
    | right _ k =>
      obtain ⟨p', hp, ha⟩ := ihb k
      exact ⟨_, Red.right _ hp, .app h1 ha⟩
  | @om a b h =>
    generalize e : Tm.app Om b = x at k
    cases k with
    | beta c d => cases e
    | left _ k =>
      injection e with e1 e2
      subst e1 e2
      rw [step_Om k]
      exact ⟨_, .refl, .om h⟩
    | right _ k =>
      injection e with e1 e2
      subst e1 e2
      exact ⟨_, .refl, .om (h.trans (.thy (.of_red (.single k))))⟩
    | lam _ => cases e

theorem Al.red {p q s : Tm} (h : Al p q) (k : Red q s) : ∃ p', Red p p' ∧ Al p' s := by
  induction k with
  | refl => exact ⟨p, .refl, h⟩
  | tail _ st ih =>
    obtain ⟨p', hp, ha⟩ := ih
    obtain ⟨p'', hp', ha'⟩ := ha.step st
    exact ⟨p'', hp.trans hp', ha'⟩

/-! ## Church-Rosser up to conjugation -/

/-- Both terms reduce to alike terms. -/
def J (a b : Tm) : Prop := ∃ p q, Red a p ∧ Al p q ∧ Red b q

theorem J.trans {a b c : Tm} (h : J a b) (k : J b c) : J a c := by
  obtain ⟨p, q, hp, ha, hq⟩ := h
  obtain ⟨q', t, hq', hb, ht⟩ := k
  obtain ⟨s, h1, h2⟩ := church_rosser hq hq'
  obtain ⟨p', hp', ha'⟩ := ha.red h1
  obtain ⟨t', ht', hb'⟩ := hb.symm.red h2
  exact ⟨p', t', hp.trans hp', ha'.trans hb'.symm, ht.trans ht'⟩

theorem T.to_J {a b : Tm} (h : T a b) : J a b := by
  induction h with
  | ax h =>
    cases h with
    | mk f g => exact ⟨_, _, .refl, .om (.swap f g), .refl⟩
  | beta a b => exact ⟨_, _, .single (.beta a b), .refl _, .refl⟩
  | refl a => exact ⟨_, _, .refl, .refl a, .refl⟩
  | symm _ ih =>
    obtain ⟨p, q, hp, ha, hq⟩ := ih
    exact ⟨q, p, hq, ha.symm, hp⟩
  | trans _ _ iha ihb => exact iha.trans ihb
  | app _ _ iha ihb =>
    obtain ⟨p, q, hp, ha, hq⟩ := iha
    obtain ⟨p', q', hp', ha', hq'⟩ := ihb
    exact ⟨_, _, Red.app hp hp', .app ha ha', Red.app hq hq'⟩
  | lam _ ih =>
    obtain ⟨p, q, hp, ha, hq⟩ := ih
    exact ⟨_, _, Red.lam hp, .lam ha, Red.lam hq⟩

theorem red_var {n : Nat} {a : Tm} (h : Red (var n) a) : a = var n := by
  induction h with
  | refl => rfl
  | tail _ s ih => subst ih; cases s

/-- A term that equals a variable in `T` reduces to it. -/
theorem red_of_T_var {a : Tm} {n : Nat} (h : T a (var n)) : Red a (var n) := by
  obtain ⟨p, q, hp, ha, hq⟩ := T.to_J h
  have e := red_var hq
  subst e
  cases ha
  exact hp

/-- The theory `T` is consistent: distinct variables are not equal. -/
theorem consistent {m n : Nat} (h : T (var m) (var n)) : m = n := by
  have e := red_var (red_of_T_var h)
  cases e
  rfl

theorem red_Om_app {a s : Tm} (h : Red (app Om a) s) : ∃ a', s = app Om a' ∧ Red a a' := by
  induction h with
  | refl => exact ⟨a, rfl, .refl⟩
  | tail _ st ih =>
    obtain ⟨a', rfl, ha⟩ := ih
    generalize e : Tm.app Om a' = x at st
    cases st with
    | beta c d => cases e
    | left _ k =>
      injection e with e1 e2
      subst e1 e2
      rw [step_Om k]
      exact ⟨a', rfl, ha⟩
    | right _ k =>
      injection e with e1 e2
      subst e1 e2
      exact ⟨_, rfl, ha.tail k⟩
    | lam _ => cases e

/-- Equal values of the trace come from conjugate arguments. -/
theorem conj_of_T {a b : Tm} (h : T (app Om a) (app Om b)) : Cj a b := by
  obtain ⟨p, q, hp, ha, hq⟩ := T.to_J h
  obtain ⟨a', rfl, ra⟩ := red_Om_app hp
  obtain ⟨b', rfl, rb⟩ := red_Om_app hq
  have ta : Cj a a' := .thy (.of_red ra)
  have tb : Cj b' b := .thy (Thy.of_red rb).symm
  generalize e : Tm.app Om a' = x at ha
  generalize e' : Tm.app Om b' = y at ha
  cases ha with
  | var n => cases e
  | con c => cases e
  | lam _ => cases e
  | app h1 h2 =>
    injection e with e1 e2
    injection e' with e3 e4
    subst e1 e2 e3 e4
    exact (ta.trans (.thy h2.to_T)).trans tb
  | om k =>
    injection e with e1 e2
    injection e' with e3 e4
    subst e2 e4
    exact (ta.trans k).trans tb

/-! ## A splitting is invariant under conjugation -/

/-- The map `b` splits through the whole domain by `R` and `S`. -/
def Split (b : Tm) : Prop := ∃ R S : Tm,
  (∀ u, T (app R (app S u)) u) ∧
  (∀ u, T (app R (app b u)) (app R u)) ∧
  (∀ v, T (app b v) v → T (app S (app R v)) v)

theorem Split.thy {a b : Tm} (h : T a b) (k : Split a) : Split b := by
  obtain ⟨R, S, h1, h2, h3⟩ := k
  refine ⟨R, S, h1, fun u => ?_, fun v hv => h3 v ((Thy.app h (.refl v)).trans hv)⟩
  exact (Thy.app (.refl R) (.app h.symm (.refl u))).trans (h2 u)

theorem Split.swap {f g : Tm} (k : Split (comp g f)) : Split (comp f g) := by
  obtain ⟨R, S, h1, h2, h3⟩ := k
  refine ⟨comp R g, comp f S, fun u => ?_, fun u => ?_, fun v hv => ?_⟩
  · refine (comp_app R g _).trans ?_
    refine (Thy.app (.refl R) (.app (.refl g) (comp_app f S u))).trans ?_
    refine (Thy.app (.refl R) (comp_app g f _).symm).trans ?_
    exact (h2 _).trans (h1 u)
  · refine (comp_app R g _).trans ?_
    refine (Thy.app (.refl R) (.app (.refl g) (comp_app f g u))).trans ?_
    refine (Thy.app (.refl R) (comp_app g f _).symm).trans ?_
    exact (h2 _).trans (comp_app R g u).symm
  · have e : T (app f (app g v)) v := (comp_app f g v).symm.trans hv
    have fx : T (app (comp g f) (app g v)) (app g v) :=
      (comp_app g f _).trans (.app (.refl g) e)
    refine (comp_app f S _).trans ?_
    refine (Thy.app (.refl f) (.app (.refl S) (comp_app R g v))).trans ?_
    exact (Thy.app (.refl f) (h3 _ fx)).trans e

theorem Split.conj {a b : Tm} (h : Cj a b) : Split a ↔ Split b := by
  induction h with
  | thy h => exact ⟨Split.thy h, Split.thy h.symm⟩
  | swap f g => exact ⟨Split.swap, Split.swap⟩
  | symm _ ih => exact ih.symm
  | trans _ _ iha ihb => exact iha.trans ihb

theorem split_I : Split I :=
  ⟨I, I, fun u => (I_app _).trans (I_app u), fun u => .app (.refl I) (I_app u),
    fun v _ => (I_app _).trans (I_app v)⟩

/-! ## No pairing in the theory of the trace law -/

theorem step_ren {ρ : Nat → Nat} {a n : Tm} (h : Step (ren ρ a) n) :
    ∃ a', Step a a' ∧ ren ρ a' = n := by
  induction a generalizing ρ n with
  | var k => cases h
  | con c => cases h
  | lam a ih =>
    cases h with
    | lam h =>
      obtain ⟨a', h1, rfl⟩ := ih h
      exact ⟨_, .lam h1, rfl⟩
  | app a b iha ihb =>
    generalize e : ren ρ (app a b) = x at h
    cases h with
    | beta c d =>
      cases a with
      | var k => cases e
      | con c => cases e
      | app _ _ => cases e
      | lam a =>
        cases e
        exact ⟨_, .beta a b, ren_inst ρ a b⟩
    | left _ h =>
      injection e with e1 e2
      subst e1 e2
      obtain ⟨a', h1, rfl⟩ := iha h
      exact ⟨_, .left b h1, rfl⟩
    | right _ h =>
      injection e with e1 e2
      subst e1 e2
      obtain ⟨b', h1, rfl⟩ := ihb h
      exact ⟨_, .right a h1, rfl⟩
    | lam _ => cases e

theorem red_ren {ρ : Nat → Nat} {a n : Tm} (h : Red (ren ρ a) n) :
    ∃ a', Red a a' ∧ ren ρ a' = n := by
  induction h with
  | refl => exact ⟨a, .refl, rfl⟩
  | tail _ s ih =>
    obtain ⟨a', h1, rfl⟩ := ih
    obtain ⟨a'', h2, h3⟩ := step_ren s
    exact ⟨a'', h1.tail h2, h3⟩

/-- A bound for the free variables. -/
def bd : Tm → Nat
  | var n => n + 1
  | con _ => 0
  | app a b => max (bd a) (bd b)
  | lam a => bd a - 1

theorem sub_bd {a : Tm} {σ : Nat → Tm} (h : ∀ n, n < bd a → σ n = var n) : sub σ a = a := by
  induction a generalizing σ with
  | var n => exact h n (Nat.lt_succ_self n)
  | con c => rfl
  | app a b iha ihb =>
    simp only [sub]
    rw [iha (fun n hn => h n (Nat.lt_of_lt_of_le hn (Nat.le_max_left _ _))),
      ihb (fun n hn => h n (Nat.lt_of_lt_of_le hn (Nat.le_max_right _ _)))]
  | lam a ih =>
    simp only [sub]
    congr 1
    refine ih (fun n hn => ?_)
    cases n with
    | zero => rfl
    | succ n =>
      have hn' : n < bd (lam a) := by simp only [bd]; omega
      simp [ups, h n hn', ren]

theorem pair_sub (σ : Nat → Tm) (a b : Tm) : sub σ (pair a b) = pair (sub σ a) (sub σ b) := by
  simp [pair, sub, sub_shift, ups]

/-- No operations on terms form a surjective pairing in the theory of the trace law. -/
theorem no_pairing (N : Nat) (D : Tm → Tm → Tm) (P Q : Tm → Tm)
    (hP : ∀ a b, T (P (D a b)) a) (hQ : ∀ a b, T (Q (D a b)) b)
    (hD : ∀ u, T (D (P u) (Q u)) u)
    (cP : ∀ a b, T a b → T (P a) (P b)) (cQ : ∀ a b, T a b → T (Q a) (Q b))
    (sD : ∀ σ : Nat → Tm, (∀ n, n < N → σ n = var n) →
      ∀ a b, sub σ (D a b) = D (sub σ a) (sub σ b))
    (sP : ∀ σ : Nat → Tm, (∀ n, n < N → σ n = var n) → ∀ a, sub σ (P a) = P (sub σ a))
    (sQ : ∀ σ : Nat → Tm, (∀ n, n < N → σ n = var n) → ∀ a, sub σ (Q a) = Q (sub σ a)) :
    False := by
  have dsub : ∀ σ : Nat → Tm, (∀ n, n < N → σ n = var n) →
      ∀ a b, sub σ (D (P a) (Q b)) = D (P (sub σ a)) (Q (sub σ b)) := by
    intro σ h a b
    rw [sD σ h, sP σ h, sQ σ h]
  let M := D (P (var N)) (Q (var (N + 1)))
  let ρ : Nat → Nat := fun n => if n = N ∨ n = N + 1 then N + 2 else n
  have hρ : ∀ n, n < N → (fun n => var (ρ n)) n = var n := by
    intro n hn
    have : ¬ (n = N ∨ n = N + 1) := by omega
    simp [ρ, this]
  have e1 : ren ρ M = D (P (var (N + 2))) (Q (var (N + 2))) := by
    rw [ren_eq_sub]
    simp only [M]
    rw [dsub _ hρ]
    simp [sub, ρ]
  have h5 : Red (ren ρ M) (var (N + 2)) := by
    rw [e1]; exact red_of_T_var (hD _)
  obtain ⟨a', h6, h7⟩ := red_ren h5
  cases a' with
  | con c => cases h7
  | app _ _ => cases h7
  | lam _ => cases h7
  | var k =>
    have tk : T M (var k) := .of_red h6
    have hk : ρ k = N + 2 := by simpa [ren] using h7
    by_cases c0 : k = N
    · rw [c0] at tk
      have a1 : T (Q (var N)) (Q (var (N + 1))) := (cQ _ _ tk.symm).trans (hQ _ _)
      let σ : Nat → Tm := fun n =>
        if n = N then D (var 0) (var 0) else if n = N + 1 then D (var 0) (var 1) else var n
      have hσ : ∀ n, n < N → σ n = var n := by
        intro n hn
        have h1 : n ≠ N := by omega
        have h2 : n ≠ N + 1 := by omega
        simp [σ, h1, h2]
      have a2 := T.sub a1 σ
      rw [sQ σ hσ, sQ σ hσ] at a2
      have a3 : sub σ (var N) = D (var 0) (var 0) := by simp [sub, σ]
      have a4 : sub σ (var (N + 1)) = D (var 0) (var 1) := by simp [sub, σ]
      rw [a3, a4] at a2
      exact absurd (consistent (((hQ _ _).symm.trans a2).trans (hQ _ _))) (by decide)
    · by_cases c1 : k = N + 1
      · rw [c1] at tk
        have a1 : T (P (var (N + 1))) (P (var N)) := (cP _ _ tk.symm).trans (hP _ _)
        let σ : Nat → Tm := fun n =>
          if n = N then D (var 0) (var 0) else if n = N + 1 then D (var 1) (var 0) else var n
        have hσ : ∀ n, n < N → σ n = var n := by
          intro n hn
          have h1 : n ≠ N := by omega
          have h2 : n ≠ N + 1 := by omega
          simp [σ, h1, h2]
        have a2 := T.sub a1 σ
        rw [sP σ hσ, sP σ hσ] at a2
        have a3 : sub σ (var N) = D (var 0) (var 0) := by simp [sub, σ]
        have a4 : sub σ (var (N + 1)) = D (var 1) (var 0) := by simp [sub, σ]
        rw [a3, a4] at a2
        exact absurd (consistent (((hP _ _).symm.trans a2).trans (hP _ _))) (by decide)
      · have hk2 : k = N + 2 := by
          simp only [ρ, c0, c1, or_self, if_false] at hk
          exact hk
        rw [hk2] at tk
        let σ : Nat → Tm := fun n => if n = N + 2 then var (N + 3) else var n
        have hσ : ∀ n, n < N → σ n = var n := by
          intro n hn
          have h1 : n ≠ N + 2 := by omega
          simp [σ, h1]
        have a2 := T.sub tk σ
        have e3 : sub σ M = M := by
          simp only [M]
          rw [dsub σ hσ]
          simp [sub, σ]
        rw [e3] at a2
        have a3 : sub σ (var (N + 2)) = var (N + 3) := by simp [sub, σ]
        rw [a3] at a2
        have := consistent (tk.symm.trans a2)
        omega

theorem no_split_r : ¬ Split r := by
  rintro ⟨R, S, h1, h2, h3⟩
  have rr : ∀ u, T (app r (app r u)) (app r u) := by
    intro u
    refine (r_app _).trans (Thy.trans ?_ (r_app u).symm)
    have a1 : ∀ x : Tm, T (app (app r x) K) (app x K) := fun x =>
      ((Thy.app (r_app x) (.refl K)).trans (pair_app _ _ _)).trans (K_app _ _)
    have a2 : ∀ x : Tm, T (app (app r x) Ks) (app x Ks) := fun x =>
      ((Thy.app (r_app x) (.refl Ks)).trans (pair_app _ _ _)).trans (Ks_app _ _)
    exact pair_congr (a1 (ren Nat.succ u)) (a2 (ren Nat.succ u))
  have h4 : ∀ u, T (app S (app R u)) (app r u) := fun u =>
    (Thy.app (.refl S) (h2 u).symm).trans (h3 _ (rr u))
  have rK : ∀ a b : Tm, T (app (app r (pair a b)) K) a := fun a b =>
    (((Thy.app (r_app _) (.refl K)).trans (pair_app _ _ _)).trans (K_app _ _)).trans
      ((pair_app _ _ _).trans (K_app _ _))
  have rKs : ∀ a b : Tm, T (app (app r (pair a b)) Ks) b := fun a b =>
    (((Thy.app (r_app _) (.refl Ks)).trans (pair_app _ _ _)).trans (Ks_app _ _)).trans
      ((pair_app _ _ _).trans (Ks_app _ _))
  have sR : ∀ σ : Nat → Tm, (∀ n, n < max (bd R) (bd S) → σ n = var n) → sub σ R = R := fun σ h =>
    sub_bd (fun n hn => h n (Nat.lt_of_lt_of_le hn (Nat.le_max_left _ _)))
  have sS : ∀ σ : Nat → Tm, (∀ n, n < max (bd R) (bd S) → σ n = var n) → sub σ S = S := fun σ h =>
    sub_bd (fun n hn => h n (Nat.lt_of_lt_of_le hn (Nat.le_max_right _ _)))
  refine no_pairing (max (bd R) (bd S)) (fun a b => app R (pair a b)) (fun u => app (app S u) K)
    (fun u => app (app S u) Ks) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun a b => (Thy.app (h4 _) (.refl K)).trans (rK a b)
  · exact fun a b => (Thy.app (h4 _) (.refl Ks)).trans (rKs a b)
  · exact fun u => ((Thy.app (.refl R) (r_app (app S u)).symm).trans (h2 _)).trans (h1 u)
  · exact fun a b h => .app (.app (.refl S) h) (.refl K)
  · exact fun a b h => .app (.app (.refl S) h) (.refl Ks)
  · intro σ h a b; simp only [sub, pair_sub, sR σ h]
  · intro σ h a; simp only [sub, sS σ h, sub_K]
  · intro σ h a; simp only [sub, sS σ h, sub_Ks]

/-! ## The theorem -/

/-- Surjective pairing proves `Ω I = Ω r` over the trace law, and the trace law does not. -/
theorem not_conservative : TSP (app Om I) (app Om r) ∧ ¬ T (app Om I) (app Om r) :=
  ⟨tsp_proves, fun h => no_split_r ((Split.conj (conj_of_T h)).mp split_I)⟩

/-!
# Part 2. Systems of equations

A system with one unknown is given by two terms `M`, `N` in which at most the index `0` is free.
Its extension adds a new constant `u` with the equation `M[u] = N[u]`.
The theorem `criterion` states that this extension is conservative over every lambda theory
exactly if the system has a solution by terms in beta conversion.
-/

/-- Beta conversion. -/
abbrev Beta : Tm → Tm → Prop := Thy (fun _ _ => False)

theorem Thy.mono {A B : Tm → Tm → Prop} (h : ∀ a b, A a b → Thy B a b) {a b : Tm}
    (k : Thy A a b) : Thy B a b := by
  induction k with
  | ax k => exact h _ _ k
  | beta a b => exact .beta a b
  | refl a => exact .refl a
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ ih => exact .lam ih

theorem beta_to {B : Tm → Tm → Prop} {a b : Tm} (h : Beta a b) : Thy B a b :=
  Thy.mono (fun _ _ k => k.elim) h

theorem Thy.sub {A : Tm → Tm → Prop}
    (hA : ∀ (σ : Nat → Tm) a b, A a b → Thy A (Pairing.sub σ a) (Pairing.sub σ b)) {a b : Tm}
    (k : Thy A a b) (σ : Nat → Tm) : Thy A (Pairing.sub σ a) (Pairing.sub σ b) := by
  induction k generalizing σ with
  | ax k => exact hA σ _ _ k
  | beta a b => rw [sub_inst]; exact .beta _ _
  | refl a => exact .refl _
  | symm _ ih => exact (ih σ).symm
  | trans _ _ ih1 ih2 => exact (ih1 σ).trans (ih2 σ)
  | app _ _ ih1 ih2 => exact .app (ih1 σ) (ih2 σ)
  | lam _ ih => exact .lam (ih _)

theorem beta_sub {a b : Tm} (h : Beta a b) (σ : Nat → Tm) : Beta (sub σ a) (sub σ b) :=
  Thy.sub (fun _ _ _ k => k.elim) h σ

theorem inst_congr {A : Tm → Tm → Prop} (M : Tm) {s t : Tm} (h : Thy A s t) :
    Thy A (inst M s) (inst M t) :=
  ((Thy.beta M s).symm.trans (.app (.refl (lam M)) h)).trans (.beta M t)

theorem pair_fst {A : Tm → Tm → Prop} {a b c d : Tm} (h : Thy A (pair a b) (pair c d)) :
    Thy A a c :=
  (((pair_app a b K).trans (K_app a b)).symm.trans (.app h (.refl K))).trans
    ((pair_app c d K).trans (K_app c d))

theorem pair_snd {A : Tm → Tm → Prop} {a b c d : Tm} (h : Thy A (pair a b) (pair c d)) :
    Thy A b d :=
  (((pair_app a b Ks).trans (Ks_app a b)).symm.trans (.app h (.refl Ks))).trans
    ((pair_app c d Ks).trans (Ks_app c d))

theorem pair_eq {A : Tm → Tm → Prop} {a b c d : Tm} (h : Thy A a c) (k : Thy A b d) :
    Thy A (pair a b) (pair c d) := by
  have e : ∀ {x y : Tm}, Thy A x y → Thy A (pair x b) (pair y b) ∧ Thy A (pair a x) (pair a y) := by
    intro x y h
    have l := Thy.beta (Ax := A) (pair (var 0) (ren Nat.succ b))
    have r := Thy.beta (Ax := A) (pair (ren Nat.succ a) (var 0))
    have el : ∀ z, inst (pair (var 0) (ren Nat.succ b)) z = pair z b := by
      intro z; unfold inst; rw [pair_sub, inst_shift]; rfl
    have er : ∀ z, inst (pair (ren Nat.succ a) (var 0)) z = pair a z := by
      intro z; unfold inst; rw [pair_sub, inst_shift]; rfl
    refine ⟨?_, ?_⟩
    · have l1 := l x
      have l2 := l y
      rw [el] at l1 l2
      exact (l1.symm.trans (.app (.refl _) h)).trans l2
    · have r1 := r x
      have r2 := r y
      rw [er] at r1 r2
      exact (r1.symm.trans (.app (.refl _) h)).trans r2
  have e' : ∀ {x y : Tm}, Thy A x y → Thy A (pair c x) (pair c y) := by
    intro x y h
    have r := Thy.beta (Ax := A) (pair (ren Nat.succ c) (var 0))
    have er : ∀ z, inst (pair (ren Nat.succ c) (var 0)) z = pair c z := by
      intro z; unfold inst; rw [pair_sub, inst_shift]; rfl
    have r1 := r x
    have r2 := r y
    rw [er] at r1 r2
    exact (r1.symm.trans (.app (.refl _) h)).trans r2
  exact (e h).1.trans (e' k)

/-! ## Constants -/

/-- The constant `c` does not occur in the term. -/
def NoCon (c : Nat) : Tm → Prop
  | var _ => True
  | con d => d ≠ c
  | app a b => NoCon c a ∧ NoCon c b
  | lam a => NoCon c a

/-- Replacement of the constants by terms. -/
def cs (f : Nat → Tm) : Tm → Tm
  | var n => var n
  | con c => f c
  | app a b => app (cs f a) (cs f b)
  | lam a => lam (cs f a)

/-- A term that no substitution changes. -/
def Cld (a : Tm) : Prop := ∀ σ : Nat → Tm, sub σ a = a

theorem cs_ren {f : Nat → Tm} (hf : ∀ c, Cld (f c)) (ρ : Nat → Nat) (a : Tm) :
    cs f (ren ρ a) = ren ρ (cs f a) := by
  induction a generalizing ρ with
  | var n => rfl
  | con c => simp only [ren, cs]; rw [ren_eq_sub, hf c]
  | app a b iha ihb => simp only [ren, cs, iha, ihb]
  | lam a ih => simp only [ren, cs, ih]

theorem cs_sub {f : Nat → Tm} (hf : ∀ c, Cld (f c)) (σ : Nat → Tm) (a : Tm) :
    cs f (sub σ a) = sub (fun n => cs f (σ n)) (cs f a) := by
  induction a generalizing σ with
  | var n => rfl
  | con c => simp only [sub, cs]; rw [hf c]
  | app a b iha ihb => simp only [sub, cs, iha, ihb]
  | lam a ih =>
    simp only [sub, cs, ih]
    congr 1
    refine sub_ext (fun n => ?_) _
    cases n with
    | zero => rfl
    | succ n => exact cs_ren hf _ _

theorem cs_inst {f : Nat → Tm} (hf : ∀ c, Cld (f c)) (a b : Tm) :
    cs f (inst a b) = inst (cs f a) (cs f b) := by
  unfold inst
  rw [cs_sub hf]
  exact sub_ext (fun n => by cases n <;> rfl) _

theorem cs_id {f : Nat → Tm} {a : Tm} (h : ∀ c, ¬ NoCon c a → f c = con c) : cs f a = a := by
  induction a with
  | var n => rfl
  | con c => exact h c (fun k => k rfl)
  | app a b iha ihb =>
    simp only [cs]
    rw [iha (fun c hc => h c (fun k => hc k.1)), ihb (fun c hc => h c (fun k => hc k.2))]
  | lam a ih => simp only [cs]; rw [ih h]

theorem Thy.cs {A B : Tm → Tm → Prop} {f : Nat → Tm} (hf : ∀ c, Cld (f c))
    (h : ∀ a b, A a b → Thy B (Pairing.cs f a) (Pairing.cs f b)) {a b : Tm} (k : Thy A a b) :
    Thy B (Pairing.cs f a) (Pairing.cs f b) := by
  induction k with
  | ax k => exact h _ _ k
  | beta a b => rw [cs_inst hf]; exact .beta _ _
  | refl a => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ ih => exact .lam ih

theorem NoCon.ren {c : Nat} {a : Tm} (h : NoCon c a) (ρ : Nat → Nat) :
    NoCon c (Pairing.ren ρ a) := by
  induction a generalizing ρ with
  | var n => trivial
  | con d => exact h
  | app a b iha ihb => exact ⟨iha h.1 ρ, ihb h.2 ρ⟩
  | lam a ih => exact ih h _

theorem NoCon.pair {c : Nat} {a b : Tm} (ha : NoCon c a) (hb : NoCon c b) :
    NoCon c (Pairing.pair a b) :=
  ⟨⟨trivial, ha.ren _⟩, hb.ren _⟩

/-! ## The theory that tests a system -/

/-- Two closed equations. The constant `p` has the value `a` on the pairs `[x, M[x]]`
and the value `b` on the pairs `[x, N[x]]`. -/
inductive Two (M N : Tm) (p a b : Nat) : Tm → Tm → Prop
  | left : Two M N p a b (lam (app (con p) (pair (var 0) M))) (lam (con a))
  | right : Two M N p a b (lam (app (con p) (pair (var 0) N))) (lam (con b))

theorem test_inst {A : Tm → Tm → Prop} {M : Tm} {p a : Nat}
    (h : Thy A (lam (app (con p) (pair (var 0) M))) (lam (con a))) (t : Tm) :
    Thy A (app (con p) (pair t (inst M t))) (con a) := by
  have h1 := Thy.beta (Ax := A) (app (con p) (pair (var 0) M)) t
  have e : inst (app (con p) (pair (var 0) M)) t = app (con p) (pair t (inst M t)) := by
    simp only [inst, sub, pair_sub, one]
  rw [e] at h1
  exact (h1.symm.trans (.app h (.refl t))).trans (.beta (con a) t)

/-- Parallel reduction with the two values of the test constant. -/
inductive Pr (p a b : Nat) (L R : Tm → Prop) : Tm → Tm → Prop
  | var (n : Nat) : Pr p a b L R (var n) (var n)
  | con (c : Nat) : Pr p a b L R (con c) (con c)
  | app {x x' y y' : Tm} : Pr p a b L R x x' → Pr p a b L R y y' →
      Pr p a b L R (app x y) (app x' y')
  | lam {x x' : Tm} : Pr p a b L R x x' → Pr p a b L R (lam x) (lam x')
  | beta {x x' y y' : Tm} : Pr p a b L R x x' → Pr p a b L R y y' →
      Pr p a b L R (app (lam x) y) (inst x' y')
  | left {x : Tm} : L x → Pr p a b L R (app (con p) x) (con a)
  | right {x : Tm} : R x → Pr p a b L R (app (con p) x) (con b)

section Test

variable {p a b : Nat} {L R : Tm → Prop}

theorem Pr.refl (x : Tm) : Pr p a b L R x x := by
  induction x with
  | var n => exact .var n
  | con c => exact .con c
  | app x y ihx ihy => exact .app ihx ihy
  | lam x ih => exact .lam ih

theorem Pr.sub_var (sL : ∀ (σ : Nat → Tm) x, L x → L (sub σ x))
    (sR : ∀ (σ : Nat → Tm) x, R x → R (sub σ x)) {x y : Tm} (h : Pr p a b L R x y)
    (ρ : Nat → Nat) : Pr p a b L R (ren ρ x) (ren ρ y) := by
  induction h generalizing ρ with
  | var n => exact .var _
  | con c => exact .con c
  | app _ _ ih1 ih2 => exact .app (ih1 ρ) (ih2 ρ)
  | lam _ ih => exact .lam (ih _)
  | beta _ _ ih1 ih2 => rw [ren_inst]; exact .beta (ih1 _) (ih2 ρ)
  | left h => exact .left (by rw [ren_eq_sub]; exact sL _ _ h)
  | right h => exact .right (by rw [ren_eq_sub]; exact sR _ _ h)

theorem Pr.sub (sL : ∀ (σ : Nat → Tm) x, L x → L (Pairing.sub σ x))
    (sR : ∀ (σ : Nat → Tm) x, R x → R (Pairing.sub σ x)) {x y : Tm} (h : Pr p a b L R x y)
    {σ τ : Nat → Tm} (k : ∀ n, Pr p a b L R (σ n) (τ n)) :
    Pr p a b L R (Pairing.sub σ x) (Pairing.sub τ y) := by
  have up : ∀ {σ τ : Nat → Tm}, (∀ n, Pr p a b L R (σ n) (τ n)) →
      ∀ n, Pr p a b L R (Pairing.ups σ n) (Pairing.ups τ n) := by
    intro σ τ k n
    cases n with
    | zero => exact .var 0
    | succ n => exact (k n).sub_var sL sR _
  induction h generalizing σ τ with
  | var n => exact k n
  | con c => exact .con c
  | app _ _ ih1 ih2 => exact .app (ih1 k) (ih2 k)
  | lam _ ih => exact .lam (ih (up k))
  | beta _ _ ih1 ih2 => rw [sub_inst]; exact .beta (ih1 (up k)) (ih2 k)
  | left h => exact .left (sL _ _ h)
  | right h => exact .right (sR _ _ h)

theorem Pr.inst (sL : ∀ (σ : Nat → Tm) x, L x → L (Pairing.sub σ x))
    (sR : ∀ (σ : Nat → Tm) x, R x → R (Pairing.sub σ x)) {x x' y y' : Tm}
    (h : Pr p a b L R x x') (k : Pr p a b L R y y') :
    Pr p a b L R (Pairing.inst x y) (Pairing.inst x' y') :=
  h.sub sL sR (fun n => by cases n with
    | zero => exact k
    | succ n => exact .var n)

theorem Pr.diamond (sL : ∀ (σ : Nat → Tm) x, L x → L (Pairing.sub σ x))
    (sR : ∀ (σ : Nat → Tm) x, R x → R (Pairing.sub σ x))
    (rL : ∀ x y, L x → Pr p a b L R x y → L y) (rR : ∀ x y, R x → Pr p a b L R x y → R y)
    (dis : ∀ x, L x → R x → False) {x y z : Tm} (h : Pr p a b L R x y) (k : Pr p a b L R x z) :
    ∃ u, Pr p a b L R y u ∧ Pr p a b L R z u := by
  induction h generalizing z with
  | var n => cases k; exact ⟨_, .var n, .var n⟩
  | con c => cases k; exact ⟨_, .con c, .con c⟩
  | lam _ ih =>
    cases k with
    | lam k =>
      obtain ⟨u, h1, h2⟩ := ih k
      exact ⟨_, .lam h1, .lam h2⟩
  | app h1 h2 ih1 ih2 =>
    cases k with
    | app k1 k2 =>
      obtain ⟨u, e1, e2⟩ := ih1 k1
      obtain ⟨v, e3, e4⟩ := ih2 k2
      exact ⟨_, .app e1 e3, .app e2 e4⟩
    | beta k1 k2 =>
      obtain ⟨u, e1, e2⟩ := ih1 (.lam k1)
      obtain ⟨v, e3, e4⟩ := ih2 k2
      cases h1 with
      | lam h1 =>
        cases e1 with
        | lam e1 =>
          cases e2 with
          | lam e2 => exact ⟨_, .beta e1 e3, e2.inst sL sR e4⟩
    | left hl => cases h1; exact ⟨_, .left (rL _ _ hl h2), .con a⟩
    | right hr => cases h1; exact ⟨_, .right (rR _ _ hr h2), .con b⟩
  | beta h1 h2 ih1 ih2 =>
    cases k with
    | app k1 k2 =>
      cases k1 with
      | lam k1 =>
        obtain ⟨u, e1, e2⟩ := ih1 k1
        obtain ⟨v, e3, e4⟩ := ih2 k2
        exact ⟨_, e1.inst sL sR e3, .beta e2 e4⟩
    | beta k1 k2 =>
      obtain ⟨u, e1, e2⟩ := ih1 k1
      obtain ⟨v, e3, e4⟩ := ih2 k2
      exact ⟨_, e1.inst sL sR e3, e2.inst sL sR e4⟩
  | left hl =>
    cases k with
    | app k1 k2 => cases k1; exact ⟨_, .con a, .left (rL _ _ hl k2)⟩
    | left _ => exact ⟨_, .con a, .con a⟩
    | right hr => exact (dis _ hl hr).elim
  | right hr =>
    cases k with
    | app k1 k2 => cases k1; exact ⟨_, .con b, .right (rR _ _ hr k2)⟩
    | left hl => exact (dis _ hl hr).elim
    | right _ => exact ⟨_, .con b, .con b⟩

end Test

theorem Star.map {α β : Type} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (h : ∀ x y, r x y → s (f x) (f y)) {x y : α} (k : Star r x y) : Star s (f x) (f y) := by
  induction k with
  | refl => exact .refl
  | tail _ k ih => exact ih.tail (h _ _ k)

section System

variable {M N : Tm} {p a b : Nat}

theorem sub_unk (hM : bd M ≤ 1) (σ : Nat → Tm) : sub (ups σ) M = M :=
  sub_bd (fun n hn => by
    have h0 : n = 0 := by omega
    subst h0
    rfl)

theorem inst_unk (hM : bd M ≤ 1) (σ : Nat → Tm) (t : Tm) :
    sub σ (inst M t) = inst M (sub σ t) := by
  rw [sub_inst, sub_unk hM]

theorem inst_var0 (hM : bd M ≤ 1) : inst M (var 0) = M :=
  sub_bd (fun n hn => by
    have h0 : n = 0 := by omega
    subst h0
    rfl)

theorem Two.sub (hM : bd M ≤ 1) (hN : bd N ≤ 1) (σ : Nat → Tm) (x y : Tm)
    (h : Two M N p a b x y) :
    Thy (Two M N p a b) (Pairing.sub σ x) (Pairing.sub σ y) := by
  cases h with
  | left =>
    have e : Pairing.sub σ (lam (app (con p) (pair (var 0) M))) =
        lam (app (con p) (pair (var 0) M)) := by
      simp only [Pairing.sub, pair_sub, sub_unk hM, ups]
    rw [e]; exact .ax .left
  | right =>
    have e : Pairing.sub σ (lam (app (con p) (pair (var 0) N))) =
        lam (app (con p) (pair (var 0) N)) := by
      simp only [Pairing.sub, pair_sub, sub_unk hN, ups]
    rw [e]; exact .ax .right

/-- If the two values are equal in the test theory, then the system has a solution there. -/
theorem solution_of_test (hM : bd M ≤ 1) (hN : bd N ≤ 1) (hab : a ≠ b)
    (h : Thy (Two M N p a b) (con a) (con b)) :
    ∃ t, Thy (Two M N p a b) (inst M t) (inst N t) := by
  apply Classical.byContradiction
  intro hs
  let E := Thy (Two M N p a b)
  let L : Tm → Prop := fun x => ∃ t, E x (pair t (inst M t))
  let R : Tm → Prop := fun x => ∃ t, E x (pair t (inst N t))
  have sE : ∀ {x y}, E x y → ∀ σ : Nat → Tm, E (sub σ x) (sub σ y) := fun h σ =>
    Thy.sub (Two.sub hM hN) h σ
  have sL : ∀ (σ : Nat → Tm) x, L x → L (sub σ x) := by
    rintro σ x ⟨t, ht⟩
    refine ⟨sub σ t, ?_⟩
    have := sE ht σ
    rw [pair_sub, inst_unk hM] at this
    exact this
  have sR : ∀ (σ : Nat → Tm) x, R x → R (sub σ x) := by
    rintro σ x ⟨t, ht⟩
    refine ⟨sub σ t, ?_⟩
    have := sE ht σ
    rw [pair_sub, inst_unk hN] at this
    exact this
  have toE : ∀ x y, Pr p a b L R x y → E x y := by
    intro x y h
    induction h with
    | var n => exact .refl _
    | con c => exact .refl _
    | app _ _ ih1 ih2 => exact .app ih1 ih2
    | lam _ ih => exact .lam ih
    | beta _ _ ih1 ih2 => exact (Thy.app (.lam ih1) ih2).trans (.beta _ _)
    | left h =>
      obtain ⟨t, ht⟩ := h
      exact (Thy.app (.refl _) ht).trans (test_inst (.ax .left) t)
    | right h =>
      obtain ⟨t, ht⟩ := h
      exact (Thy.app (.refl _) ht).trans (test_inst (.ax .right) t)
  have rL : ∀ x y, L x → Pr p a b L R x y → L y := by
    rintro x y ⟨t, ht⟩ h
    exact ⟨t, (toE _ _ h).symm.trans ht⟩
  have rR : ∀ x y, R x → Pr p a b L R x y → R y := by
    rintro x y ⟨t, ht⟩ h
    exact ⟨t, (toE _ _ h).symm.trans ht⟩
  have dis : ∀ x, L x → R x → False := by
    rintro x ⟨t, ht⟩ ⟨s, hs'⟩
    have e := ht.symm.trans hs'
    exact hs ⟨t, (pair_snd e).trans (inst_congr N (pair_fst e).symm)⟩
  have conf : ∀ {x y z : Tm}, Star (Pr p a b L R) x y → Star (Pr p a b L R) x z →
      ∃ u, Star (Pr p a b L R) y u ∧ Star (Pr p a b L R) z u := fun h k =>
    Star.confluent (fun _ _ _ h k => Pr.diamond sL sR rL rR dis h k) h k
  have join : ∀ {x y : Tm}, E x y →
      ∃ u, Star (Pr p a b L R) x u ∧ Star (Pr p a b L R) y u := by
    intro x y h
    induction h with
    | ax h =>
      cases h with
      | left =>
        refine ⟨_, .single (.lam (.left ⟨var 0, ?_⟩)), .refl⟩
        rw [inst_var0 hM]; exact .refl _
      | right =>
        refine ⟨_, .single (.lam (.right ⟨var 0, ?_⟩)), .refl⟩
        rw [inst_var0 hN]; exact .refl _
    | beta c d => exact ⟨_, .single (.beta (.refl c) (.refl d)), .refl⟩
    | refl c => exact ⟨_, .refl, .refl⟩
    | symm _ ih =>
      obtain ⟨u, h1, h2⟩ := ih
      exact ⟨u, h2, h1⟩
    | trans _ _ ih1 ih2 =>
      obtain ⟨u, h1, h2⟩ := ih1
      obtain ⟨v, h3, h4⟩ := ih2
      obtain ⟨s, h5, h6⟩ := conf h2 h3
      exact ⟨s, h1.trans h5, h4.trans h6⟩
    | app _ _ ih1 ih2 =>
      obtain ⟨u, h1, h2⟩ := ih1
      obtain ⟨v, h3, h4⟩ := ih2
      have l : ∀ {c c' d : Tm}, Star (Pr p a b L R) c c' →
          Star (Pr p a b L R) (app c d) (app c' d) := fun h =>
        Star.map (fun c => app c _) (fun _ _ h => .app h (.refl _)) h
      have r : ∀ {c d d' : Tm}, Star (Pr p a b L R) d d' →
          Star (Pr p a b L R) (app c d) (app c d') := fun h =>
        Star.map (fun d => app _ d) (fun _ _ h => .app (.refl _) h) h
      exact ⟨_, (l h1).trans (r h3), (l h2).trans (r h4)⟩
    | lam _ ih =>
      obtain ⟨u, h1, h2⟩ := ih
      exact ⟨_, Star.map lam (fun _ _ h => .lam h) h1, Star.map lam (fun _ _ h => .lam h) h2⟩
  have nf : ∀ {c : Nat} {u : Tm}, Star (Pr p a b L R) (con c) u → u = con c := by
    intro c u h
    induction h with
    | refl => rfl
    | tail _ k ih => subst ih; cases k; rfl
  obtain ⟨u, h1, h2⟩ := join h
  have e := (nf h1).symm.trans (nf h2)
  injection e with e
  exact hab e

theorem Cld_I : Cld I := fun _ => rfl
theorem Cld_Ks : Cld Ks := fun _ => rfl
theorem Cld_con (c : Nat) : Cld (con c) := fun _ => rfl

/-- A solution in the test theory gives a solution in beta conversion. -/
theorem beta_solution (hap : a ≠ p) (hbp : b ≠ p) (cM : ∀ c, NoCon c M) (cN : ∀ c, NoCon c N)
    (h : ∃ t, Thy (Two M N p a b) (inst M t) (inst N t)) : ∃ t, Beta (inst M t) (inst N t) := by
  obtain ⟨t, h⟩ := h
  let f : Nat → Tm := fun c => if c = p then Ks else if c = a ∨ c = b then I else con c
  have hf : ∀ c, Cld (f c) := by
    intro c
    by_cases h1 : c = p
    · simp only [f, h1, if_true]; exact Cld_Ks
    · by_cases h2 : c = a ∨ c = b
      · simp only [f, h1, h2, if_false, if_true]; exact Cld_I
      · simp only [f, h1, h2, if_false]; exact Cld_con c
  have eM : cs f M = M := cs_id (fun c hc => (hc (cM c)).elim)
  have eN : cs f N = N := cs_id (fun c hc => (hc (cN c)).elim)
  have KsI : ∀ x : Tm, Beta (app Ks x) I := fun x => Thy.beta (lam (var 0)) x
  refine ⟨cs f t, ?_⟩
  have key : ∀ x y, Two M N p a b x y → Beta (cs f x) (cs f y) := by
    intro x y k
    have fp : f p = Ks := by simp [f]
    have val : ∀ c : Nat, (c = a ∨ c = b) → ∀ X : Tm,
        Beta (cs f (lam (app (con p) X))) (cs f (lam (con c))) := by
      intro c hc X
      simp only [cs, fp]
      have h1 : c ≠ p := by
        cases hc with
        | inl h => rw [h]; exact hap
        | inr h => rw [h]; exact hbp
      have : f c = I := by simp [f, h1, hc]
      rw [this]
      exact .lam (KsI _)
    cases k with
    | left => exact val a (.inl rfl) _
    | right => exact val b (.inr rfl) _
  have k := Thy.cs hf key h
  rw [cs_inst hf, cs_inst hf, eM, eN] at k
  exact k

end System

/-- An extension by a new constant `u` with `M[u] = N[u]` is conservative over every lambda
theory exactly if the system `M[x] = N[x]` has a solution in beta conversion. -/
theorem criterion (M N : Tm) (hM : bd M ≤ 1) (hN : bd N ≤ 1) (cM : ∀ c, NoCon c M)
    (cN : ∀ c, NoCon c N) (u : Nat) :
    (∃ t, Beta (inst M t) (inst N t)) ↔
      ∀ E : Tm → Tm → Prop, (∀ x y, E x y → NoCon u x ∧ NoCon u y) →
        ∀ x y, NoCon u x → NoCon u y →
          Thy (fun x y => E x y ∨ (x = inst M (con u) ∧ y = inst N (con u))) x y →
            Thy E x y := by
  constructor
  · rintro ⟨t, ht⟩ E hE x y hx hy h
    let t0 := sub (fun _ => I) t
    have c0 : Cld t0 := fun σ => by
      show sub σ (sub (fun _ => I) t) = sub (fun _ => I) t
      rw [sub_sub]; rfl
    have h0 : Beta (inst M t0) (inst N t0) := by
      have := beta_sub ht (fun _ => I)
      rw [inst_unk hM, inst_unk hN] at this
      exact this
    let f : Nat → Tm := fun c => if c = u then t0 else con c
    have hf : ∀ c, Cld (f c) := by
      intro c
      by_cases h1 : c = u
      · simp only [f, h1, if_true]; exact c0
      · simp only [f, h1, if_false]; exact Cld_con c
    have fu : f u = t0 := by simp [f]
    have fix : ∀ z, NoCon u z → cs f z = z := fun z hz => cs_id (fun c hc => by
      have : c ≠ u := fun e => hc (e ▸ hz)
      simp [f, this])
    have eM : cs f M = M := fix M (cM u)
    have eN : cs f N = N := fix N (cN u)
    have key := Thy.cs (B := E) hf (fun x y k => by
      cases k with
      | inl k => rw [fix x (hE x y k).1, fix y (hE x y k).2]; exact .ax k
      | inr k =>
        rw [k.1, k.2, cs_inst hf, cs_inst hf, eM, eN]
        show Thy E (inst M (f u)) (inst N (f u))
        rw [fu]
        exact beta_to h0) h
    rw [fix x hx, fix y hy] at key
    exact key
  · intro h
    have n1 : ∀ {d : Nat}, d ≠ u → NoCon u (con d) := fun h => h
    have hE : ∀ x y, Two M N (u + 1) (u + 2) (u + 3) x y → NoCon u x ∧ NoCon u y := by
      intro x y k
      cases k with
      | left => exact ⟨⟨n1 (by omega), NoCon.pair trivial (cM u)⟩, n1 (by omega)⟩
      | right => exact ⟨⟨n1 (by omega), NoCon.pair trivial (cN u)⟩, n1 (by omega)⟩
    have k := h (Two M N (u + 1) (u + 2) (u + 3)) hE (con (u + 2)) (con (u + 3))
      (n1 (by omega)) (n1 (by omega)) ?_
    · exact beta_solution (by omega) (by omega) cM cN (solution_of_test hM hN (by omega) k)
    · have l := test_inst (M := M) (.ax (.inl (Two.left (M := M) (N := N) (p := u + 1)
        (a := u + 2) (b := u + 3)))) (con u) (A := fun x y =>
          Two M N (u + 1) (u + 2) (u + 3) x y ∨ (x = inst M (con u) ∧ y = inst N (con u)))
      have r := test_inst (M := N) (.ax (.inl (Two.right (M := M) (N := N) (p := u + 1)
        (a := u + 2) (b := u + 3)))) (con u) (A := fun x y =>
          Two M N (u + 1) (u + 2) (u + 3) x y ∨ (x = inst M (con u) ∧ y = inst N (con u)))
      refine l.symm.trans (Thy.trans ?_ r)
      exact .app (.refl _) (pair_eq (.refl _) (.ax (.inr ⟨rfl, rfl⟩)))

/-! ## Surjective pairing as a system -/

/-- The three parts of a triple `[d, [p, q]]`. -/
def dT (x : Tm) : Tm := app x K
def pT (x : Tm) : Tm := app (app x Ks) K
def qT (x : Tm) : Tm := app (app x Ks) Ks

/-- The left sides of the closed axioms of surjective pairing for the unknown triple. -/
def MS : Tm :=
  pair (lam (lam (app (pT (var 2)) (app (app (dT (var 2)) (var 1)) (var 0)))))
    (pair (lam (lam (app (qT (var 2)) (app (app (dT (var 2)) (var 1)) (var 0)))))
      (lam (app (app (dT (var 1)) (app (pT (var 1)) (var 0))) (app (qT (var 1)) (var 0)))))

/-- The right sides `λx y. x`, `λx y. y`, `λx. x`. -/
def NS : Tm := pair K (pair Ks I)

/-- The shift by one index. -/
abbrev sh (t : Tm) : Tm := ren Nat.succ t

theorem inst_MS (t : Tm) : inst MS t =
    pair (lam (lam (app (pT (sh (sh t))) (app (app (dT (sh (sh t))) (var 1)) (var 0)))))
      (pair (lam (lam (app (qT (sh (sh t))) (app (app (dT (sh (sh t))) (var 1)) (var 0)))))
        (lam (app (app (dT (sh t)) (app (pT (sh t)) (var 0))) (app (qT (sh t)) (var 0))))) := by
  unfold inst MS
  rw [pair_sub, pair_sub]
  rfl

theorem inst_NS (t : Tm) : inst NS t = NS := by
  unfold inst NS
  rw [pair_sub, pair_sub]
  rfl

theorem two_args {A : Tm → Tm → Prop} (X a b : Tm) :
    Thy A (app (app (lam (lam X)) a) b) (sub (one b) (sub (ups (one a)) X)) :=
  (Thy.app (.beta (lam X) a) (.refl b)).trans (.beta (sub (ups (one a)) X) b)

theorem sh2 (a b t : Tm) : sub (one b) (sub (ups (one a)) (sh (sh t))) = t := by
  rw [sub_shift, inst_shift, inst_shift]

/-- No lambda terms form a surjective pairing in beta conversion. -/
theorem no_pairing_beta : ¬ ∃ t, Beta (inst MS t) (inst NS t) := by
  rintro ⟨t, h⟩
  rw [inst_MS, inst_NS] at h
  have h1 := pair_fst h
  have h2 := pair_fst (pair_snd h)
  have h3 := pair_snd (pair_snd h)
  have hP : ∀ a b, Beta (app (pT t) (app (app (dT t) a) b)) a := by
    intro a b
    have e := two_args (A := fun _ _ => False)
      (app (pT (sh (sh t))) (app (app (dT (sh (sh t))) (var 1)) (var 0))) a b
    have e' : sub (one b) (sub (ups (one a))
        (app (pT (sh (sh t))) (app (app (dT (sh (sh t))) (var 1)) (var 0)))) =
        app (pT t) (app (app (dT t) a) b) := by
      simp only [pT, dT, sub, sh2, sub_K, sub_Ks]
      show app _ (app (app _ (sub (one b) (sh a))) b) = _
      rw [inst_shift]
    rw [e'] at e
    exact (e.symm.trans (.app (.app h1 (.refl a)) (.refl b))).trans (K_app a b)
  have hQ : ∀ a b, Beta (app (qT t) (app (app (dT t) a) b)) b := by
    intro a b
    have e := two_args (A := fun _ _ => False)
      (app (qT (sh (sh t))) (app (app (dT (sh (sh t))) (var 1)) (var 0))) a b
    have e' : sub (one b) (sub (ups (one a))
        (app (qT (sh (sh t))) (app (app (dT (sh (sh t))) (var 1)) (var 0)))) =
        app (qT t) (app (app (dT t) a) b) := by
      simp only [qT, dT, sub, sh2, sub_K, sub_Ks]
      show app _ (app (app _ (sub (one b) (sh a))) b) = _
      rw [inst_shift]
    rw [e'] at e
    exact (e.symm.trans (.app (.app h2 (.refl a)) (.refl b))).trans (Ks_app a b)
  have hD : ∀ a, Beta (app (app (dT t) (app (pT t) a)) (app (qT t) a)) a := by
    intro a
    have e := Thy.beta (Ax := fun _ _ => False)
      (app (app (dT (sh t)) (app (pT (sh t)) (var 0))) (app (qT (sh t)) (var 0))) a
    have e' : inst (app (app (dT (sh t)) (app (pT (sh t)) (var 0))) (app (qT (sh t)) (var 0))) a =
        app (app (dT t) (app (pT t) a)) (app (qT t) a) := by
      simp only [inst, pT, qT, dT, sub, inst_shift, sub_K, sub_Ks, one]
    rw [e'] at e
    exact (e.symm.trans (.app h3 (.refl a))).trans (I_app a)
  have st : ∀ σ : Nat → Tm, (∀ n, n < bd t → σ n = var n) → sub σ t = t := fun σ h => sub_bd h
  refine no_pairing (bd t) (fun a b => app (app (dT t) a) b) (fun a => app (pT t) a)
    (fun a => app (qT t) a) (fun a b => beta_to (hP a b)) (fun a b => beta_to (hQ a b))
    (fun a => beta_to (hD a)) (fun a b h => .app (.refl _) h) (fun a b h => .app (.refl _) h)
    ?_ ?_ ?_
  · intro σ h a b; simp only [dT, sub, st σ h, sub_K]
  · intro σ h a; simp only [pT, sub, st σ h, sub_K, sub_Ks]
  · intro σ h a; simp only [qT, sub, st σ h, sub_Ks]

/-- The constants of the pairing solve the system. -/
theorem pairing_solves {A : Tm → Tm → Prop} (hA : ∀ x y, SP x y → A x y) :
    Thy A (inst MS (pair (con 0) (pair (con 1) (con 2)))) (inst NS
      (pair (con 0) (pair (con 1) (con 2)))) := by
  rw [inst_MS, inst_NS]
  have s : sh (pair (con 0) (pair (con 1) (con 2))) = pair (con 0) (pair (con 1) (con 2)) := rfl
  rw [s, s]
  have d : Thy A (dT (pair (con 0) (pair (con 1) (con 2)))) (con 0) :=
    (pair_app _ _ _).trans (K_app _ _)
  have pq : Thy A (app (pair (con 0) (pair (con 1) (con 2))) Ks) (pair (con 1) (con 2)) :=
    (pair_app _ _ _).trans (Ks_app _ _)
  have p : Thy A (pT (pair (con 0) (pair (con 1) (con 2)))) (con 1) :=
    (Thy.app pq (.refl K)).trans ((pair_app _ _ _).trans (K_app _ _))
  have q : Thy A (qT (pair (con 0) (pair (con 1) (con 2)))) (con 2) :=
    (Thy.app pq (.refl Ks)).trans ((pair_app _ _ _).trans (Ks_app _ _))
  refine pair_eq ?_ (pair_eq ?_ ?_)
  · refine .lam (.lam ?_)
    exact (Thy.app p (.app (.app d (.refl _)) (.refl _))).trans (.ax (hA _ _ (.fst _ _)))
  · refine .lam (.lam ?_)
    exact (Thy.app q (.app (.app d (.refl _)) (.refl _))).trans (.ax (hA _ _ (.snd _ _)))
  · refine .lam ?_
    exact (Thy.app (.app d (.app p (.refl _))) (.app q (.refl _))).trans (.ax (hA _ _ (.sur _)))

/-- The theory of two closed equations that recognizes surjective pairings. -/
abbrev Rec : Tm → Tm → Prop := Two MS NS 3 4 5

/-- Surjective pairing identifies the constants `4` and `5` over the theory `Rec`,
and the theory itself does not. -/
theorem not_conservative_rec :
    Thy (fun x y => Rec x y ∨ SP x y) (con 4) (con 5) ∧ ¬ Thy Rec (con 4) (con 5) := by
  constructor
  · have l := test_inst (M := MS) (A := fun x y => Rec x y ∨ SP x y) (.ax (.inl .left))
      (pair (con 0) (pair (con 1) (con 2)))
    have r := test_inst (M := NS) (A := fun x y => Rec x y ∨ SP x y) (.ax (.inl .right))
      (pair (con 0) (pair (con 1) (con 2)))
    refine l.symm.trans (Thy.trans ?_ r)
    exact .app (.refl _) (pair_eq (.refl _) (pairing_solves (fun _ _ h => .inr h)))
  · intro h
    refine no_pairing_beta (beta_solution (M := MS) (N := NS) (by decide) (by decide) ?_ ?_
      (solution_of_test (by decide) (by decide) (by decide) h))
    · intro c; simp [MS, NoCon, pair, ren, upr, pT, qT, dT, K, Ks]
    · intro c; simp [NS, NoCon, pair, ren, upr, K, Ks, I]

/-!
# Part 3. Combinatory Logic

The pairing axioms are equations between terms here, without a rule for abstraction.
The base theory adds two constants and one equation scheme to Combinatory Logic.
-/

end Pairing

namespace CombLogic

open Pairing (Star)

/-- Terms of Combinatory Logic with variables and constants. -/
inductive Cl where
  | var : Nat → Cl
  | con : Nat → Cl
  | S : Cl
  | K : Cl
  | app : Cl → Cl → Cl

open Cl

/-- Substitution. -/
def sub (σ : Nat → Cl) : Cl → Cl
  | var n => σ n
  | con c => con c
  | S => S
  | K => K
  | app a b => app (sub σ a) (sub σ b)

/-- Renaming of the variables. -/
def ren (ρ : Nat → Nat) : Cl → Cl
  | var n => var (ρ n)
  | con c => con c
  | S => S
  | K => K
  | app a b => app (ren ρ a) (ren ρ b)

/-- Replacement of the constants. -/
def cs (f : Nat → Cl) : Cl → Cl
  | var n => var n
  | con c => f c
  | S => S
  | K => K
  | app a b => app (cs f a) (cs f b)

/-- A bound for the variables. -/
def bd : Cl → Nat
  | var n => n + 1
  | con _ => 0
  | S => 0
  | K => 0
  | app a b => max (bd a) (bd b)

/-- The theory generated by a set of equations over Combinatory Logic. -/
inductive Thy (Ax : Cl → Cl → Prop) : Cl → Cl → Prop
  | ax {a b : Cl} : Ax a b → Thy Ax a b
  | k (a b : Cl) : Thy Ax (app (app K a) b) a
  | s (a b c : Cl) : Thy Ax (app (app (app S a) b) c) (app (app a c) (app b c))
  | refl (a : Cl) : Thy Ax a a
  | symm {a b : Cl} : Thy Ax a b → Thy Ax b a
  | trans {a b c : Cl} : Thy Ax a b → Thy Ax b c → Thy Ax a c
  | app {a a' b b' : Cl} : Thy Ax a a' → Thy Ax b b' → Thy Ax (app a b) (app a' b')

/-- Weak equality. -/
abbrev Weak : Cl → Cl → Prop := Thy (fun _ _ => False)

/-- Parallel reduction. The constant `3` has the value `4` on the terms in `L`. -/
inductive Par (L : Cl → Prop) : Cl → Cl → Prop
  | var (n : Nat) : Par L (var n) (var n)
  | con (c : Nat) : Par L (con c) (con c)
  | S : Par L S S
  | K : Par L K K
  | app {a a' b b' : Cl} : Par L a a' → Par L b b' → Par L (app a b) (app a' b')
  | k {a a' : Cl} (b : Cl) : Par L a a' → Par L (app (app K a) b) a'
  | s {a a' b b' c c' : Cl} : Par L a a' → Par L b b' → Par L c c' →
      Par L (app (app (app S a) b) c) (app (app a' c') (app b' c'))
  | law {t : Cl} : L t → Par L (app (con 3) t) (con 4)

theorem Par.refl {L : Cl → Prop} (a : Cl) : Par L a a := by
  induction a with
  | var n => exact .var n
  | con c => exact .con c
  | S => exact .S
  | K => exact .K
  | app a b iha ihb => exact .app iha ihb

theorem Par.diamond {L : Cl → Prop} (hL : ∀ x y, L x → Par L x y → L y) {x y z : Cl}
    (h : Par L x y) (k : Par L x z) : ∃ u, Par L y u ∧ Par L z u := by
  induction h generalizing z with
  | var n => cases k; exact ⟨_, .var n, .var n⟩
  | con c => cases k; exact ⟨_, .con c, .con c⟩
  | S => cases k; exact ⟨_, .S, .S⟩
  | K => cases k; exact ⟨_, .K, .K⟩
  | app h1 h2 ih1 ih2 =>
    cases k with
    | app k1 k2 =>
      obtain ⟨u, e1, e2⟩ := ih1 k1
      obtain ⟨v, e3, e4⟩ := ih2 k2
      exact ⟨_, .app e1 e3, .app e2 e4⟩
    | k _ k1 =>
      obtain ⟨u, e1, e2⟩ := ih1 (.app .K k1)
      cases h1 with
      | app h11 h12 =>
        cases h11
        cases e2 with
        | app e21 e22 =>
          cases e21
          cases e1 with
          | app _ e12 => exact ⟨_, .k _ e12, e22⟩
    | s k1 k2 k3 =>
      obtain ⟨u, e1, e2⟩ := ih1 (.app (.app .S k1) k2)
      obtain ⟨v, e3, e4⟩ := ih2 k3
      cases h1 with
      | app h11 h12 =>
        cases h11 with
        | app h111 h112 =>
          cases h111
          cases e2 with
          | app e21 e22 =>
            cases e21 with
            | app e211 e212 =>
              cases e211
              cases e1 with
              | app e11 e12 =>
                cases e11 with
                | app _ e112 =>
                  exact ⟨_, .s e112 e12 e3, .app (.app e212 e4) (.app e22 e4)⟩
    | law hl => cases h1; exact ⟨_, .law (hL _ _ hl h2), .con 4⟩
  | k b h ih =>
    cases k with
    | app k1 k2 =>
      cases k1 with
      | app k11 k12 =>
        cases k11
        obtain ⟨u, e1, e2⟩ := ih k12
        exact ⟨_, e1, .k _ e2⟩
    | k _ k1 =>
      obtain ⟨u, e1, e2⟩ := ih k1
      exact ⟨_, e1, e2⟩
  | s h1 h2 h3 ih1 ih2 ih3 =>
    cases k with
    | app k1 k2 =>
      cases k1 with
      | app k11 k12 =>
        cases k11 with
        | app k111 k112 =>
          cases k111
          obtain ⟨u, e1, e2⟩ := ih1 k112
          obtain ⟨v, e3, e4⟩ := ih2 k12
          obtain ⟨w, e5, e6⟩ := ih3 k2
          exact ⟨_, .app (.app e1 e5) (.app e3 e5), .s e2 e4 e6⟩
    | s k1 k2 k3 =>
      obtain ⟨u, e1, e2⟩ := ih1 k1
      obtain ⟨v, e3, e4⟩ := ih2 k2
      obtain ⟨w, e5, e6⟩ := ih3 k3
      exact ⟨_, .app (.app e1 e5) (.app e3 e5), .app (.app e2 e6) (.app e4 e6)⟩
  | law hl =>
    cases k with
    | app k1 k2 => cases k1; exact ⟨_, .con 4, .law (hL _ _ hl k2)⟩
    | law _ => exact ⟨_, .con 4, .con 4⟩

/-- Equal terms have a common reduct, if the same holds for the axioms. -/
theorem join {L : Cl → Prop} {Ax : Cl → Cl → Prop} (hL : ∀ x y, L x → Par L x y → L y)
    (hA : ∀ x y, Ax x y → ∃ u, Star (Par L) x u ∧ Star (Par L) y u) {x y : Cl} (h : Thy Ax x y) :
    ∃ u, Star (Par L) x u ∧ Star (Par L) y u := by
  induction h with
  | ax h => exact hA _ _ h
  | k a b => exact ⟨_, .single (.k _ (.refl a)), .refl⟩
  | s a b c => exact ⟨_, .single (.s (.refl a) (.refl b) (.refl c)), .refl⟩
  | refl a => exact ⟨_, .refl, .refl⟩
  | symm _ ih =>
    obtain ⟨u, h1, h2⟩ := ih
    exact ⟨u, h2, h1⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨u, h1, h2⟩ := ih1
    obtain ⟨v, h3, h4⟩ := ih2
    obtain ⟨s, h5, h6⟩ := Star.confluent (fun _ _ _ h k => Par.diamond hL h k) h2 h3
    exact ⟨s, h1.trans h5, h4.trans h6⟩
  | app _ _ ih1 ih2 =>
    obtain ⟨u, h1, h2⟩ := ih1
    obtain ⟨v, h3, h4⟩ := ih2
    have l : ∀ {c c' d : Cl}, Star (Par L) c c' → Star (Par L) (app c d) (app c' d) := fun h =>
      Star.map (fun c => app c _) (fun _ _ h => .app h (.refl _)) h
    have r : ∀ {c d d' : Cl}, Star (Par L) d d' → Star (Par L) (app c d) (app c d') := fun h =>
      Star.map (fun d => app _ d) (fun _ _ h => .app (.refl _) h) h
    exact ⟨_, (l h1).trans (r h3), (l h2).trans (r h4)⟩

theorem Thy.mono {A B : Cl → Cl → Prop} (h : ∀ a b, A a b → Thy B a b) {a b : Cl}
    (k : Thy A a b) : Thy B a b := by
  induction k with
  | ax k => exact h _ _ k
  | k a b => exact .k a b
  | s a b c => exact .s a b c
  | refl a => exact .refl a
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | app _ _ ih1 ih2 => exact .app ih1 ih2

theorem par_thy {L : Cl → Prop} {Ax : Cl → Cl → Prop}
    (h : ∀ t, L t → Thy Ax (app (con 3) t) (con 4)) {x y : Cl} (k : Par L x y) : Thy Ax x y := by
  induction k with
  | var n => exact .refl _
  | con c => exact .refl _
  | S => exact .refl _
  | K => exact .refl _
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | k b _ ih => exact (Thy.k _ b).trans ih
  | s _ _ _ ih1 ih2 ih3 => exact (Thy.s _ _ _).trans (.app (.app ih1 ih3) (.app ih2 ih3))
  | law hl => exact h _ hl

/-! ## Facts on weak equality -/

/-- No redexes of the test constant. -/
abbrev No : Cl → Prop := fun _ => False

theorem weak_join {x y : Cl} (h : Weak x y) : ∃ u, Star (Par No) x u ∧ Star (Par No) y u :=
  join (fun _ _ h _ => h) (fun _ _ h => h.elim) h

theorem star_weak {x y : Cl} (h : Star (Par No) x y) : Weak x y := by
  induction h with
  | refl => exact .refl _
  | tail _ k ih => exact ih.trans (par_thy (fun _ h => h.elim) k)

theorem nf_K {u : Cl} (h : Star (Par No) K u) : u = K := by
  induction h with
  | refl => rfl
  | tail _ k ih => subst ih; cases k; rfl

theorem nf_S {u : Cl} (h : Star (Par No) S u) : u = S := by
  induction h with
  | refl => rfl
  | tail _ k ih => subst ih; cases k; rfl

theorem nf_var {n : Nat} {u : Cl} (h : Star (Par No) (var n) u) : u = var n := by
  induction h with
  | refl => rfl
  | tail _ k ih => subst ih; cases k; rfl

theorem K_ne_S (h : Weak K S) : False := by
  obtain ⟨u, h1, h2⟩ := weak_join h
  have e := (nf_K h1).symm.trans (nf_S h2)
  cases e

theorem weak_sub {x y : Cl} (h : Weak x y) (σ : Nat → Cl) : Weak (sub σ x) (sub σ y) := by
  induction h with
  | ax h => exact h.elim
  | k a b => exact .k _ _
  | s a b c => exact .s _ _ _
  | refl a => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | app _ _ ih1 ih2 => exact .app ih1 ih2

theorem ren_bd {a : Cl} {ρ : Nat → Nat} (h : ∀ n, n < bd a → ρ n = n) : ren ρ a = a := by
  induction a with
  | var n => simp only [ren]; rw [h n (Nat.lt_succ_self n)]
  | con c => rfl
  | S => rfl
  | K => rfl
  | app a b iha ihb =>
    simp only [ren]
    rw [iha (fun n hn => h n (Nat.lt_of_lt_of_le hn (Nat.le_max_left _ _))),
      ihb (fun n hn => h n (Nat.lt_of_lt_of_le hn (Nat.le_max_right _ _)))]

theorem sub_bd {a : Cl} {σ : Nat → Cl} (h : ∀ n, n < bd a → σ n = var n) : sub σ a = a := by
  induction a with
  | var n => exact h n (Nat.lt_succ_self n)
  | con c => rfl
  | S => rfl
  | K => rfl
  | app a b iha ihb =>
    simp only [sub]
    rw [iha (fun n hn => h n (Nat.lt_of_lt_of_le hn (Nat.le_max_left _ _))),
      ihb (fun n hn => h n (Nat.lt_of_lt_of_le hn (Nat.le_max_right _ _)))]

/-- A reduction lifts along a renaming, since the rules do not compare variables. -/
theorem par_ren {ρ : Nat → Nat} {x n : Cl} (h : Par No x n) :
    ∀ a, ren ρ a = x → ∃ a', Par No a a' ∧ ren ρ a' = n := by
  induction h with
  | var n => intro a e; exact ⟨a, .refl a, e⟩
  | con c => intro a e; exact ⟨a, .refl a, e⟩
  | S => intro a e; exact ⟨a, .refl a, e⟩
  | K => intro a e; exact ⟨a, .refl a, e⟩
  | app _ _ ih1 ih2 =>
    intro a e
    cases a with
    | var _ => cases e
    | con _ => cases e
    | S => cases e
    | K => cases e
    | app a b =>
      injection e with e1 e2
      obtain ⟨a', h1, e1⟩ := ih1 a e1
      obtain ⟨b', h2, e2⟩ := ih2 b e2
      exact ⟨_, .app h1 h2, by simp only [ren, e1, e2]⟩
  | k b _ ih =>
    intro a e
    cases a with
    | var _ => cases e
    | con _ => cases e
    | S => cases e
    | K => cases e
    | app a c =>
      injection e with e1 e2
      cases a with
      | var _ => cases e1
      | con _ => cases e1
      | S => cases e1
      | K => cases e1
      | app k a =>
        injection e1 with e3 e4
        cases k with
        | var _ => cases e3
        | con _ => cases e3
        | S => cases e3
        | app _ _ => cases e3
        | K =>
          obtain ⟨a', h1, e5⟩ := ih a e4
          exact ⟨a', .k c h1, e5⟩
  | s _ _ _ ih1 ih2 ih3 =>
    intro a e
    cases a with
    | var _ => cases e
    | con _ => cases e
    | S => cases e
    | K => cases e
    | app a c =>
      injection e with e1 e2
      cases a with
      | var _ => cases e1
      | con _ => cases e1
      | S => cases e1
      | K => cases e1
      | app a b =>
        injection e1 with e3 e4
        cases a with
        | var _ => cases e3
        | con _ => cases e3
        | S => cases e3
        | K => cases e3
        | app s a =>
          injection e3 with e5 e6
          cases s with
          | var _ => cases e5
          | con _ => cases e5
          | K => cases e5
          | app _ _ => cases e5
          | S =>
            obtain ⟨a', h1, i1⟩ := ih1 a e6
            obtain ⟨b', h2, i2⟩ := ih2 b e4
            obtain ⟨c', h3, i3⟩ := ih3 c e2
            exact ⟨_, .s h1 h2 h3, by simp only [ren, i1, i2, i3]⟩
  | law h => exact h.elim

theorem star_ren {ρ : Nat → Nat} {a n : Cl} (h : Star (Par No) (ren ρ a) n) :
    ∃ a', Star (Par No) a a' ∧ ren ρ a' = n := by
  induction h with
  | refl => exact ⟨a, .refl, rfl⟩
  | tail _ k ih =>
    obtain ⟨a', h1, e⟩ := ih
    obtain ⟨a'', h2, e'⟩ := par_ren k a' e
    exact ⟨a'', h1.tail h2, e'⟩

/-- Seven instances of the pairing axioms have no solution in Combinatory Logic. -/
theorem no_instances (d p q : Cl)
    (p1 : Weak (app p (app (app d K) K)) K) (p2 : Weak (app p (app (app d S) S)) S)
    (p3 : Weak (app p (app (app d K) S)) K)
    (q1 : Weak (app q (app (app d K) K)) K) (q2 : Weak (app q (app (app d S) S)) S)
    (q3 : Weak (app q (app (app d K) S)) S)
    (sur : Weak (app (app d (app p (var 0))) (app q (var 0))) (var 0)) : False := by
  let N := max (bd d) (max (bd p) (bd q)) + 1
  let M := app (app d (app p (var N))) (app q (var (N + 1)))
  let ρ : Nat → Nat := fun n => if n = N ∨ n = N + 1 then 0 else n
  have hd : bd d < N := by simp only [N]; omega
  have hp : bd p < N := by simp only [N]; omega
  have hq : bd q < N := by simp only [N]; omega
  have r0 : ∀ n, n < N → ρ n = n := by
    intro n hn
    have : ¬ (n = N ∨ n = N + 1) := by omega
    simp [ρ, this]
  have e1 : ren ρ M = app (app d (app p (var 0))) (app q (var 0)) := by
    have a1 : ρ N = 0 := by simp [ρ]
    have a2 : ρ (N + 1) = 0 := by simp [ρ]
    simp only [M, ren]
    rw [ren_bd (fun n hn => r0 n (by omega)), ren_bd (fun n hn => r0 n (by omega)),
      ren_bd (fun n hn => r0 n (by omega)), a1, a2]
  obtain ⟨u, h1, h2⟩ := weak_join sur
  have h3 := nf_var h2
  subst h3
  rw [← e1] at h1
  obtain ⟨a', h4, h5⟩ := star_ren h1
  cases a' with
  | con _ => cases h5
  | S => cases h5
  | K => cases h5
  | app _ _ => cases h5
  | var k =>
    have hk : ρ k = 0 := by simpa [ren] using h5
    have w : Weak M (var k) := star_weak h4
    have inst : ∀ X Y : Cl, Weak (app (app d (app p X)) (app q Y))
        (sub (fun n => if n = N then X else if n = N + 1 then Y else var n) (var k)) := by
      intro X Y
      have s0 : ∀ n, n < N → (fun n => if n = N then X else if n = N + 1 then Y else var n) n =
          var n := by
        intro n hn
        have h1 : n ≠ N := by omega
        have h2 : n ≠ N + 1 := by omega
        simp [h1, h2]
      have := weak_sub w (fun n => if n = N then X else if n = N + 1 then Y else var n)
      have e : sub (fun n => if n = N then X else if n = N + 1 then Y else var n) M =
          app (app d (app p X)) (app q Y) := by
        simp only [M, sub]
        rw [sub_bd (fun n hn => s0 n (by omega)), sub_bd (fun n hn => s0 n (by omega)),
          sub_bd (fun n hn => s0 n (by omega))]
        simp
      rw [e] at this
      exact this
    have c : ∀ {a b a' b' : Cl}, Weak a a' → Weak b b' → Weak (app (app d a) b) (app (app d a') b') :=
      fun h k => .app (.app (.refl d) h) k
    have KS := (c p1 q2).symm.trans (inst (app (app d K) K) (app (app d S) S))
    by_cases k0 : k = N
    · have e : sub (fun n => if n = N then app (app d K) K else if n = N + 1 then app (app d S) S
          else var n) (var k) = app (app d K) K := by simp [sub, k0]
      rw [e] at KS
      exact K_ne_S ((q1.symm.trans (.app (.refl q) KS.symm)).trans q3)
    · by_cases k1 : k = N + 1
      · have e : sub (fun n => if n = N then app (app d K) K else if n = N + 1 then app (app d S) S
            else var n) (var k) = app (app d S) S := by simp [sub, k1]
        rw [e] at KS
        exact K_ne_S ((p3.symm.trans (.app (.refl p) KS)).trans p2)
      · have e : ∀ X Y : Cl, sub (fun n => if n = N then X else if n = N + 1 then Y
            else var n) (var k) = var k := by intro X Y; simp [sub, k0, k1]
        have a1 := (c p1 q1).symm.trans (inst (app (app d K) K) (app (app d K) K))
        have a2 := (c p2 q2).symm.trans (inst (app (app d S) S) (app (app d S) S))
        rw [e] at a1 a2
        exact K_ne_S ((p1.symm.trans (.app (.refl p) (a1.trans a2.symm))).trans p2)

/-! ## Pairs -/

def I : Cl := app (app S K) K
def B : Cl := app (app S (app K S)) K
def C : Cl := app (app S (app (app B B) S)) (app K K)
/-- The combinator `V x y z = z x y`. -/
def V : Cl := app (app B C) (app C I)
/-- The pair `V x y`. -/
def pr (x y : Cl) : Cl := app (app V x) y

section Pairs

variable {A : Cl → Cl → Prop}

theorem I_app (x : Cl) : Thy A (app I x) x := (Thy.s K K x).trans (.k x _)

theorem B_app (f g x : Cl) : Thy A (app (app (app B f) g) x) (app f (app g x)) := by
  have h1 : Thy A (app B f) (app S (app K f)) :=
    (Thy.s (app K S) K f).trans (.app (.k S f) (.refl _))
  exact ((Thy.app (.app h1 (.refl g)) (.refl x)).trans (.s (app K f) g x)).trans
    (.app (.k f x) (.refl _))

theorem C_app (f x y : Cl) : Thy A (app (app (app C f) x) y) (app (app f y) x) := by
  have h1 : Thy A (app C f) (app (app B (app S f)) K) :=
    (Thy.s (app (app B B) S) (app K K) f).trans (.app (B_app B S f) (.k K f))
  have h2 : Thy A (app (app C f) x) (app (app S f) (app K x)) :=
    (Thy.app h1 (.refl x)).trans (B_app (app S f) K x)
  exact ((Thy.app h2 (.refl y)).trans (.s f (app K x) y)).trans (.app (.refl _) (.k x y))

theorem pr_app (x y z : Cl) : Thy A (app (pr x y) z) (app (app z x) y) := by
  have h1 : Thy A (app V x) (app C (app (app C I) x)) := B_app C (app C I) x
  have h2 : Thy A (app (pr x y) z) (app (app (app (app C I) x) z) y) :=
    (Thy.app (.app h1 (.refl y)) (.refl z)).trans (C_app (app (app C I) x) y z)
  exact h2.trans (.app ((C_app I x z).trans (.app (I_app z) (.refl x))) (.refl y))

theorem KI_app (x y : Cl) : Thy A (app (app (app K I) x) y) y :=
  (Thy.app (.k I x) (.refl y)).trans (I_app y)

theorem pr_fst {a b c d : Cl} (h : Thy A (pr a b) (pr c d)) : Thy A a c :=
  (((pr_app a b K).trans (.k a b)).symm.trans (.app h (.refl K))).trans
    ((pr_app c d K).trans (.k c d))

theorem pr_snd {a b c d : Cl} (h : Thy A (pr a b) (pr c d)) : Thy A b d :=
  (((pr_app a b (app K I)).trans (KI_app a b)).symm.trans (.app h (.refl _))).trans
    ((pr_app c d (app K I)).trans (KI_app c d))

theorem pr_eq {a b c d : Cl} (h : Thy A a c) (k : Thy A b d) : Thy A (pr a b) (pr c d) :=
  .app (.app (.refl V) h) k

end Pairs

/-! ## The theorem -/

/-- The argument `x` and the values of seven instances of the pairing axioms. -/
def tup (d p q x : Cl) : Cl :=
  pr x (pr (app p (app (app d K) K)) (pr (app p (app (app d S) S)) (pr (app p (app (app d K) S))
    (pr (app q (app (app d K) K)) (pr (app q (app (app d S) S)) (pr (app q (app (app d K) S))
      (app (app d (app p x)) (app q x))))))))

/-- The values that the pairing axioms give. -/
def val (x : Cl) : Cl := pr x (pr K (pr S (pr K (pr K (pr S (pr S x))))))

/-- The equation scheme of the base theory. -/
inductive Law : Cl → Cl → Prop
  | mk (d p q x : Cl) : Law (app (con 3) (tup d p q x)) (con 4)

/-- Surjective pairing for the constants `0`, `1` and `2`. -/
inductive SP : Cl → Cl → Prop
  | fst (x y : Cl) : SP (app (con 1) (app (app (con 0) x) y)) x
  | snd (x y : Cl) : SP (app (con 2) (app (app (con 0) x) y)) y
  | sur (x : Cl) : SP (app (app (con 0) (app (con 1) x)) (app (con 2) x)) x

theorem law_cs {x y : Cl} (h : Thy Law x y) :
    Weak (cs (fun c => if c = 3 then app K K else if c = 4 then K else con c) x)
      (cs (fun c => if c = 3 then app K K else if c = 4 then K else con c) y) := by
  induction h with
  | ax h =>
    cases h with
    | mk d p q x => exact .k K _
  | k a b => exact .k _ _
  | s a b c => exact .s _ _ _
  | refl a => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | app _ _ ih1 ih2 => exact .app ih1 ih2

/-- Surjective pairing is not conservative over the theory of the scheme `Law`. -/
theorem not_conservative :
    Thy (fun x y => Law x y ∨ SP x y) (app (con 3) (val (var 0))) (con 4) ∧
      ¬ Thy Law (app (con 3) (val (var 0))) (con 4) := by
  constructor
  · refine Thy.trans (.app (.refl _) ?_) (.ax (.inl (.mk (con 0) (con 1) (con 2) (var 0))))
    have f : ∀ x y, Thy (fun x y => Law x y ∨ SP x y) x (app (con 1) (app (app (con 0) x) y)) :=
      fun x y => (Thy.ax (.inr (.fst x y))).symm
    have g : ∀ x y, Thy (fun x y => Law x y ∨ SP x y) y (app (con 2) (app (app (con 0) x) y)) :=
      fun x y => (Thy.ax (.inr (.snd x y))).symm
    exact pr_eq (.refl _) (pr_eq (f _ _) (pr_eq (f _ _) (pr_eq (f _ _) (pr_eq (g _ _)
      (pr_eq (g _ _) (pr_eq (g _ _) (Thy.ax (.inr (.sur _))).symm))))))
  · intro h
    let L : Cl → Prop := fun t => ∃ d p q x, Thy Law t (tup d p q x)
    have toL : ∀ t, L t → Thy Law (app (con 3) t) (con 4) := by
      rintro t ⟨d, p, q, x, ht⟩
      exact (Thy.app (.refl _) ht).trans (.ax (.mk d p q x))
    have hL : ∀ x y, L x → Par L x y → L y := by
      rintro x y ⟨d, p, q, z, ht⟩ h
      exact ⟨d, p, q, z, (par_thy toL h).symm.trans ht⟩
    obtain ⟨u, h1, h2⟩ := join hL (fun x y h => by
      cases h with
      | mk d p q x => exact ⟨_, .single (.law ⟨d, p, q, x, .refl _⟩), .refl⟩) h
    have e : u = con 4 := by
      clear h1
      induction h2 with
      | refl => rfl
      | tail _ k ih => subst ih; cases k; rfl
    subst e
    have reach : ∀ u, Star (Par L) (app (con 3) (val (var 0))) u →
        L (val (var 0)) ∨ ∃ t, u = app (con 3) t ∧ Thy Law (val (var 0)) t := by
      intro u h
      induction h with
      | refl => exact .inr ⟨_, rfl, .refl _⟩
      | tail _ k ih =>
        cases ih with
        | inl h => exact .inl h
        | inr h =>
          obtain ⟨t, rfl, ht⟩ := h
          cases k with
          | app k1 k2 =>
            cases k1
            exact .inr ⟨_, rfl, ht.trans (par_thy toL k2)⟩
          | law hl =>
            obtain ⟨d, p, q, x, hx⟩ := hl
            exact .inl ⟨d, p, q, x, ht.trans hx⟩
    cases reach _ h1 with
    | inr h =>
      obtain ⟨t, e, _⟩ := h
      cases e
    | inl h =>
      obtain ⟨d, p, q, x, hx⟩ := h
      have w := law_cs hx
      let f : Nat → Cl := fun c => if c = 3 then app K K else if c = 4 then K else con c
      have w' : Weak (val (var 0)) (tup (cs f d) (cs f p) (cs f q) (cs f x)) := w
      have x0 := pr_fst w'
      have w1 := pr_snd w'
      have w2 := pr_snd w1
      have w3 := pr_snd w2
      have w4 := pr_snd w3
      have w5 := pr_snd w4
      have w6 := pr_snd w5
      have w7 := pr_snd w6
      refine no_instances (cs f d) (cs f p) (cs f q) (pr_fst w1).symm (pr_fst w2).symm
        (pr_fst w3).symm (pr_fst w4).symm (pr_fst w5).symm (pr_fst w6).symm ?_
      refine Thy.trans ?_ w7.symm
      exact .app (.app (.refl _) (.app (.refl _) x0)) (.app (.refl _) x0)

end CombLogic

#print axioms Pairing.not_conservative
#print axioms Pairing.criterion
#print axioms Pairing.not_conservative_rec
#print axioms CombLogic.not_conservative
