/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.PlaceComparison

set_option autoImplicit false

/-!
# One term rewrite rule and exponential interpretations

A pair of polynomials `P` and `Q` gives one rewrite rule over two constants, two binary symbols and unary
symbols. An exponential interpretation orients the rule if and only if `P = Q` has a solution in positive
integers. Heights and degrees show that all functions of the interpretation except one are linear for large
arguments, and the slopes of the unary symbols solve the equation. The rule always terminates. Under
Matiyasevich's theorem no algorithm decides if an exponential interpretation orients a given term rewrite rule,
even for terminating rules.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Polynomial Filter

/-! ## The rule -/

section Rule

/-- The names of the special unary symbols and the names of the unknowns. -/
def symP : ℕ := 0
def symQ : ℕ := 1
def symH : ℕ := 2
def symV (k : ℕ) : ℕ := k + 3

/-- A word of unknowns in front of a term. -/
def wordU (w : List ℕ) : T1 := w.foldr (fun k t => .u (symV k) t) .x

/-- A polynomial as a sum of words. The variable is the last summand. -/
def polU (P : List (List ℕ)) : T1 := P.foldr (fun w t => .a (wordU w) t) .x

/-- The doubled variable. -/
def dblX : T1 := .a .x .x

/-- The pairs of arguments of the two sides. -/
def expArgumentPairs (p : List (List ℕ) × List (List ℕ)) : List (T1 × T1) :=
  [(.u symP (.u symH .x), .u symH (.u symQ (.u symP .x))),
    (.u symQ (.u symH .x), .u symH (.u symH (.u symQ .x))),
    (.u symH .x, dblX),
    (.u symH .x, .b .x .x),
    (.u symH .x, wordU (p.1.flatten ++ p.2.flatten)),
    (.a dblX dblX, .a (.a dblX .x) .x),
    (.a dblX dblX, .a .x (.a .x dblX)),
    (polU p.1, polU p.2),
    (polU p.2, polU p.1)]

/-- The last pair of arguments. -/
def lastE : T1 × T1 := (.a .x .o, .a .x .z)

/-- The left side of the rule. -/
def expL (p : List (List ℕ) × List (List ℕ)) : Term (sig ℕ) ℕ := spine ((expArgumentPairs p).map Prod.fst) lastE.1 0

/-- The right side of the rule. -/
def expR (p : List (List ℕ) × List (List ℕ)) : Term (sig ℕ) ℕ := spine ((expArgumentPairs p).map Prod.snd) lastE.2 0

theorem val_wordU (F : Fns) (w : List ℕ) (v : ℕ) :
    (wordU w).val F v = wval (fun k => F.u (symV k)) w v := by
  induction w with
  | nil => rfl
  | cons k w ih => exact congrArg (F.u (symV k)) ih

/-- The leftmost leaf of the term is the variable. -/
def T1.Full : T1 → Prop
  | .x => True
  | .o => False
  | .z => False
  | .u _ t => t.Full
  | .a s _ => s.Full
  | .b s _ => s.Full

theorem full_wordU (w : List ℕ) : (wordU w).Full := by
  induction w with
  | nil => trivial
  | cons k w ih => exact ih

theorem full_polU (P : List (List ℕ)) : (polU P).Full := by
  cases P with
  | nil => trivial
  | cons w P => exact full_wordU w

theorem full_pairs (p : List (List ℕ) × List (List ℕ)) : ∀ q ∈ expArgumentPairs p, q.1.Full ∧ q.2.Full := by
  simp only [expArgumentPairs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, full_wordU _⟩,
    ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨full_polU _, full_polU _⟩, ⟨full_polU _, full_polU _⟩⟩

variable {F : Fns} {c : ℕ}

theorem le_of_strict {f : ℕ → ℕ} (h0 : c ≤ f c) (h : ∀ x y, c ≤ x → x < y → f x < f y) {x : ℕ} (hx : c ≤ x) :
    x ≤ f x := by
  induction x, hx using Nat.le_induction with
  | base => exact h0
  | succ x hx ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (h x (x + 1) hx (Nat.lt_succ_self x)))

theorem Mono.u_ge (h : Mono F c) (s : ℕ) {x : ℕ} (hx : c ≤ x) : x ≤ F.u s x :=
  le_of_strict (h.u s c le_rfl) (h.u_lt s) hx

theorem Mono.u_le (h : Mono F c) (s : ℕ) {x y : ℕ} (hx : c ≤ x) (hxy : x ≤ y) : F.u s x ≤ F.u s y := by
  rcases Nat.lt_or_eq_of_le hxy with h1 | rfl
  · exact (h.u_lt s x y hx h1).le
  · exact le_rfl

theorem Mono.a_ge_left (h : Mono F c) {x y : ℕ} (hx : c ≤ x) (hy : c ≤ y) : x ≤ F.a x y :=
  le_of_strict (f := fun x => F.a x y) (h.a c y le_rfl hy) (fun x x' h1 h2 => h.a_left x x' y h1 hy h2) hx

theorem Mono.b_ge_left (h : Mono F c) {x y : ℕ} (hx : c ≤ x) (hy : c ≤ y) : x ≤ F.b x y :=
  le_of_strict (f := fun x => F.b x y) (h.b c y le_rfl hy) (fun x x' h1 h2 => h.b_left x x' y h1 hy h2) hx

theorem Mono.b_ge_right (h : Mono F c) {x y : ℕ} (hx : c ≤ x) (hy : c ≤ y) : y ≤ F.b x y :=
  le_of_strict (f := fun y => F.b x y) (h.b x c hx le_rfl) (fun y y' h1 h2 => h.b_right x y y' hx h1 h2) hy

theorem Mono.a_ge_right (h : Mono F c) {x y : ℕ} (hx : c ≤ x) (hy : c ≤ y) : y ≤ F.a x y :=
  le_of_strict (f := fun y => F.a x y) (h.a x c hx le_rfl) (fun y y' h1 h2 => h.a_right x y y' hx h1 h2) hy

theorem Mono.val (h : Mono F c) (t : T1) {v : ℕ} (hv : c ≤ v) : c ≤ t.val F v := by
  induction t with
  | x => exact hv
  | o => exact h.o
  | z => exact h.z
  | u s t ih => exact h.u s _ ih
  | a s t h1 h2 => exact h.a _ _ h1 h2
  | b s t h1 h2 => exact h.b _ _ h1 h2

theorem Mono.val_ge (h : Mono F c) {t : T1} (ht : t.Full) {v : ℕ} (hv : c ≤ v) : v ≤ t.val F v := by
  induction t with
  | x => exact le_rfl
  | o => exact ht.elim
  | z => exact ht.elim
  | u s t ih => exact (ih ht).trans (h.u_ge s (h.val t hv))
  | a s t h1 _ => exact (h1 ht).trans (h.a_ge_left (h.val s hv) (h.val t hv))
  | b s t h1 _ => exact (h1 ht).trans (h.b_ge_left (h.val s hv) (h.val t hv))

/-- A letter of a word is at most the word. -/
theorem Mono.letter_le (h : Mono F c) {w : List ℕ} {k : ℕ} (hk : k ∈ w) {v : ℕ} (hv : c ≤ v) :
    F.u (symV k) v ≤ (wordU w).val F v := by
  induction w with
  | nil => exact absurd hk List.not_mem_nil
  | cons j w ih =>
    show _ ≤ F.u (symV j) ((wordU w).val F v)
    have h1 := h.val_ge (full_wordU w) hv
    rcases List.mem_cons.1 hk with rfl | hk
    · exact h.u_le _ hv h1
    · exact (ih hk).trans (h.u_ge _ (h.val _ hv))

end Rule

/-! ## The slopes solve the equation -/

section Necessity

variable {F : Fns} {c : ℕ}

theorem coefficients {a₁ a₂ : ℕ} (h1 : 1 ≤ a₁) (h2 : 1 ≤ a₂)
    (h3 : a₁ * (a₁ * (a₁ * 1 + a₂ * 1) + a₂ * 1) + a₂ * 1 ≤ a₁ * (a₁ * 1 + a₂ * 1) + a₂ * (a₁ * 1 + a₂ * 1))
    (h4 : a₁ * 1 + a₂ * (a₁ * 1 + a₂ * (a₁ * 1 + a₂ * 1)) ≤ a₁ * (a₁ * 1 + a₂ * 1) + a₂ * (a₁ * 1 + a₂ * 1)) :
    a₁ = 1 ∧ a₂ = 1 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h2
  have h5 : x = 0 ∧ y = 0 := by
    constructor
    · by_contra hx
      have hx' : 1 ≤ x := by omega
      nlinarith [Nat.zero_le (x * y), Nat.zero_le (x * x * y), Nat.zero_le (y * y * x), Nat.zero_le (x * x * x),
        Nat.zero_le (y * y * y), sq_nonneg ((x : ℤ) - y)]
    · by_contra hy
      have hy' : 1 ≤ y := by omega
      nlinarith [Nat.zero_le (x * y), Nat.zero_le (x * x * y), Nat.zero_le (y * y * x), Nat.zero_le (x * x * x),
        Nat.zero_le (y * y * y), sq_nonneg ((x : ℤ) - y)]
  omega

/-- If strictly monotone functions from the class orient the rule, then the slopes of the unknowns
solve the equation, and no polynomial gives the values of the first unary function for all large arguments. -/
theorem solvable_and_growth (hF : Mono F c) (ha : IsExp2 F.a) (hb : IsExp2 F.b) (hu : ∀ s, IsExp (F.u s))
    (p : List (List ℕ) × List (List ℕ))
    (h : ∀ α : ℕ → ℕ, (∀ i, c ≤ α i) →
      sval F ((expArgumentPairs p).map Prod.snd) lastE.2 α < sval F ((expArgumentPairs p).map Prod.fst) lastE.1 α) :
    SolvablePos ℕ p ∧ ¬ Pol (F.u symP) := by
  -- the domain from `d` on
  set d := max 2 c with hd_def
  have hd : 2 ≤ d := le_max_left _ _
  have hcd : c ≤ d := le_max_right _ _
  have hb1 : ∀ x y, d ≤ x → d ≤ y → x ≤ F.b x y := fun x y hx hy => hF.b_ge_left (hcd.trans hx) (hcd.trans hy)
  have hb2 : ∀ x y, d ≤ x → d ≤ y → y ≤ F.b x y := fun x y hx hy => hF.b_ge_right (hcd.trans hx) (hcd.trans hy)
  have hge : ∀ t : T1, t.Full → ∀ v, d ≤ v → v ≤ t.val F v := fun t ht v hv => hF.val_ge ht (hcd.trans hv)
  have cmp : ∀ q ∈ expArgumentPairs p, PlaceCmp F.b d (q.1.val F) (q.2.val F) := fun q hq =>
    cmp_of_mem (F := F) (q := lastE) (fun x y hx hy => hx.trans (hb1 x y hx hy))
      (fun v hv => ⟨hv.trans (hge lastE.1 trivial v hv), hv.trans (hge lastE.2 trivial v hv)⟩)
      (fun q hq v hv => ⟨hv.trans (hge _ (full_pairs p q hq).1 v hv), hv.trans (hge _ (full_pairs p q hq).2 v hv)⟩)
      (fun α hα => (h α fun i => hcd.trans (hα i)).le) hq
  simp only [expArgumentPairs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at cmp
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := cmp
  -- heights
  have big : ∀ {f : ℕ → ℕ}, (∀ v, d ≤ v → v ≤ f v) → ∀ᶠ v in atTop, v ≤ f v := fun hf =>
    (eventually_ge_atTop d).mono hf
  have hgt : ∀ {f : ℕ → ℕ}, IsExp f → (∀ v, d ≤ v → v ≤ f v) → ∃ k, Hgt k f := fun hf hf' => by
    rcases height_of_isExp hf with ⟨e, N, hN⟩ | hk
    · have h1 := hN (N + d + e + 1) (by omega)
      have h2 := hf' (N + d + e + 1) (by omega)
      omega
    · exact hk
  have u_ge : ∀ s v, d ≤ v → v ≤ F.u s v := fun s v hv => hF.u_ge s (hcd.trans hv)
  obtain ⟨kP, hP⟩ := hgt (hu symP) (u_ge symP)
  obtain ⟨kQ, hQ⟩ := hgt (hu symQ) (u_ge symQ)
  obtain ⟨kH, hH⟩ := hgt (hu symH) (u_ge symH)
  have e1 := c1.height hb hd hb1 hb2 (hP.comp hH) (hH.comp (hQ.comp hP))
  have e2 := c2.height hb hd hb1 hb2 (hQ.comp hH) (hH.comp (hH.comp hQ))
  have hQ0 : kQ = 0 := by omega
  have hH0 : kH = 0 := by omega
  subst hQ0 hH0
  -- a function at the same place as the symbol `h` is a polynomial
  have pol : ∀ {g : ℕ → ℕ}, PlaceCmp F.b d (F.u symH) g → IsExp g → (∀ v, d ≤ v → v ≤ g v) → Pol g := fun hg h1 h2 => by
    obtain ⟨j, hj⟩ := hgt h1 h2
    have h3 := hg.height hb hd hb1 hb2 hH hj
    exact hj.2.2 (by omega)
  have a_ge : ∀ v, d ≤ v → v ≤ F.a v v := hge dblX trivial
  have b_ge : ∀ v, d ≤ v → v ≤ F.b v v := hge (.b .x .x) trivial
  have w_ge := hge (wordU (p.1.flatten ++ p.2.flatten)) (full_wordU _)
  have w_exp : IsExp ((wordU (p.1.flatten ++ p.2.flatten)).val F) := by
    have h1 := isExp_wval (f := fun k => F.u (symV k)) (fun k => hu (symV k)) (p.1.flatten ++ p.2.flatten)
    have h2 : (wordU (p.1.flatten ++ p.2.flatten)).val F = wval (fun k => F.u (symV k)) (p.1.flatten ++ p.2.flatten) :=
      funext fun v => val_wordU F _ v
    rwa [h2]
  have bPol : Pol fun v => F.b v v := pol c4 hb.diag b_ge
  -- degrees
  obtain ⟨q, hq, hbq⟩ := pol2_of_diag hb bPol.up
  obtain ⟨mQ, hmQ, dQ⟩ := (hQ.2.2 rfl).dge (big (u_ge symQ))
  obtain ⟨mH, hmH, dH⟩ := (hH.2.2 rfl).dge (big (u_ge symH))
  have e3 := c2.degree hq hbq hd hb1 hb2 (Nat.mul_pos hmH hmQ) (Nat.mul_pos (Nat.mul_pos hmQ hmH) hmH)
    (dQ.comp dH hmH) (dH.comp (dH.comp dQ hmQ) (Nat.mul_pos hmQ hmH))
  have hH1 : mH = 1 := by
    have h1 : mQ * mH * mH ≤ mQ * mH * 1 := by rw [mul_one, mul_comm mQ mH]; rw [mul_comm mQ mH] at e3; exact e3
    have h2 := Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos hmQ hmH)
    omega
  subst hH1
  have bound : ∀ {g : ℕ → ℕ}, PlaceCmp F.b d (F.u symH) g → IsExp g → (∀ v, d ≤ v → v ≤ g v) →
      ∃ C, ∀ᶠ t in atTop, g t ≤ C * t := fun hg h1 h2 => by
    obtain ⟨m, hm, h3⟩ := (pol hg h1 h2).dge (big h2)
    have h4 := hg.degree hq hbq hd hb1 hb2 le_rfl hm dH h3
    have h5 : m = 1 := by omega
    subst h5
    obtain ⟨C, hC⟩ := h3
    exact ⟨C, hC.mono fun t ht => by have := ht.2; rwa [pow_one] at this⟩
  -- the binary symbols are affine
  have pos : ∀ {g : ℕ → ℕ → ℕ} {g₁ g₂ g₀ : ℕ}, (∀ x y, 2 ≤ x → 2 ≤ y → g x y = g₁ * x + g₂ * y + g₀) →
      (∀ x, d ≤ x → x ≤ g x d) → 1 ≤ g₁ := fun {g g₁ g₂ g₀} h1 h2 => by
    by_contra h0
    have h3 := h2 (d + (g₂ * d + g₀) + 1) (by omega)
    rw [h1 _ _ (by omega) hd, show g₁ = 0 by omega, zero_mul] at h3
    omega
  obtain ⟨b₁, b₂, b₀, hbA⟩ := affine2 hb (bound c4 hb.diag b_ge)
  obtain ⟨a₁, a₂, a₀, haA⟩ := affine2 ha (bound c3 ha.diag a_ge)
  have hb₁ : 1 ≤ b₁ := pos hbA fun x hx => hb1 x d hx le_rfl
  have hb₂ : 1 ≤ b₂ := pos (g := fun x y => F.b y x) (g₁ := b₂) (g₂ := b₁) (g₀ := b₀)
    (fun x y hx hy => by show F.b y x = _; rw [hbA y x hy hx]; ring) fun x hx => hb2 d x le_rfl hx
  have ha₁ : 1 ≤ a₁ := pos haA fun x hx => hF.a_ge_left (hcd.trans hx) hcd
  have ha₂ : 1 ≤ a₂ := pos (g := fun x y => F.a y x) (g₁ := a₂) (g₂ := a₁) (g₀ := a₀)
    (fun x y hx hy => by show F.a y x = _; rw [haA y x hy hx]; ring) fun x hx => hF.a_ge_right hcd (hcd.trans hx)
  have linA : ∀ {f g : ℕ → ℕ} {m n : ℕ}, Lin m f → Lin n g → Lin (a₁ * m + a₂ * n) fun v => F.a (f v) (g v) :=
    fun {f g m n} hf hg => by
      have h1 := hf.large.eventually_ge_atTop 2
      have h2 := hg.large.eventually_ge_atTop 2
      obtain ⟨h3, e, h4⟩ := hf
      obtain ⟨h5, e', h6⟩ := hg
      refine ⟨lt_of_lt_of_le (Nat.mul_pos ha₁ h3) (Nat.le_add_right _ _), a₁ * e + a₂ * e' + a₀, ?_⟩
      filter_upwards [h1, h2, h4, h6] with t h7 h8 h9 h10
      rw [haA _ _ h7 h8, h9, h10]
      ring
  have slope : ∀ {f g : ℕ → ℕ} {m n : ℕ}, PlaceCmp F.b d f g → Lin m f → Lin n g → n ≤ m := fun h1 h2 h3 =>
    h1.slope hbA hb₁ hb₂ hd h2 h3
  -- both slopes of the symbol `a` are one
  have two := linA lin_id lin_id
  have s1 := slope c6 (linA two two) (linA (linA two lin_id) lin_id)
  have s2 := slope c7 (linA two two) (linA lin_id (linA lin_id two))
  obtain ⟨h1, h2⟩ := coefficients ha₁ ha₂ s1 s2
  subst h1 h2
  -- the first unary function grows faster than each polynomial
  have noPol : ¬ Pol (F.u symP) := fun hp => by
    obtain ⟨mP, hmP, dP⟩ := hp.dge (big (u_ge symP))
    have e4 := c1.degree hq hbq hd hb1 hb2 (Nat.mul_pos Nat.one_pos hmP) (Nat.mul_pos (Nat.mul_pos hmP hmQ) Nat.one_pos)
      (dP.comp dH le_rfl) (dH.comp (dQ.comp dP hmP) (Nat.mul_pos hmP hmQ))
    rw [mul_one, one_mul] at e4
    have h1 : mQ ≤ 1 := Nat.le_of_mul_le_mul_left (by rw [mul_one]; exact e4) hmP
    have hQ1 : mQ = 1 := by omega
    subst hQ1
    have line : ∀ s, Pol (F.u s) → Dge 1 (F.u s) → ∃ m, Lin m (F.u s) := fun s h2 h3 => by
      obtain ⟨C, hC⟩ := h3
      exact h2.linear (big (u_ge s)) ⟨C, hC.mono fun t ht => by have := ht.2; rwa [pow_one] at this⟩
    obtain ⟨s, hs⟩ := line symH (hH.2.2 rfl) dH
    obtain ⟨t, ht⟩ := line symQ (hQ.2.2 rfl) dQ
    have s5 := slope c3 hs two
    have s6 := slope c2 (ht.comp hs) (hs.comp (hs.comp ht))
    rw [mul_comm t s] at s6
    have h4 : s ≤ 1 := Nat.le_of_mul_le_mul_right (by rw [one_mul]; exact s6) (Nat.mul_pos hs.1 ht.1)
    omega
  -- the unknowns
  have letter : ∀ k ∈ p.1.flatten ++ p.2.flatten, ∃ m, Lin m (F.u (symV k)) := fun k hk => by
    have h1 : ∀ v, d ≤ v → F.u (symV k) v ≤ (wordU (p.1.flatten ++ p.2.flatten)).val F v := fun v hv =>
      hF.letter_le hk (hcd.trans hv)
    obtain ⟨C, hC⟩ := bound c5 w_exp w_ge
    obtain ⟨j, hj⟩ := hgt (hu (symV k)) (u_ge _)
    obtain ⟨i, hi⟩ := hgt w_exp w_ge
    have h2 := c5.height hb hd hb1 hb2 hH hi
    have h3 := hj.le_of_frequently hi ((eventually_ge_atTop d).mono h1).frequently
    refine (hj.2.2 (by omega)).linear (big (u_ge _)) ⟨C, ?_⟩
    filter_upwards [hC, eventually_ge_atTop d] with v h4 h5
    exact (h1 v h5).trans h4
  choose! m hm using letter
  have words : ∀ w : List ℕ, (∀ k ∈ w, k ∈ p.1.flatten ++ p.2.flatten) → Lin (w.map m).prod ((wordU w).val F) := by
    intro w
    induction w with
    | nil => exact fun _ => lin_id
    | cons k w ih =>
      intro hw
      rw [List.map_cons, List.prod_cons]
      exact (hm k (hw k List.mem_cons_self)).comp (ih fun j hj => hw j (List.mem_cons_of_mem _ hj))
  have pols : ∀ P : List (List ℕ), (∀ w ∈ P, ∀ k ∈ w, k ∈ p.1.flatten ++ p.2.flatten) →
      Lin (value m P + 1) ((polU P).val F) := by
    intro P
    induction P with
    | nil => exact fun _ => lin_id
    | cons w P ih =>
      intro hP
      have h1 := linA (words w (hP w List.mem_cons_self)) (ih fun v hv => hP v (List.mem_cons_of_mem _ hv))
      have h2 : value m (w :: P) + 1 = 1 * (w.map m).prod + 1 * (value m P + 1) := by
        simp only [value, List.map_cons, List.sum_cons]
        ring
      rw [h2]
      exact h1
  have l1 := pols p.1 fun w hw k hk => List.mem_append_left _ (List.mem_flatten.2 ⟨w, hw, hk⟩)
  have l2 := pols p.2 fun w hw k hk => List.mem_append_right _ (List.mem_flatten.2 ⟨w, hw, hk⟩)
  have s3 := slope c8 l1 l2
  have s4 := slope c9 l2 l1
  have h3 : value m p.1 = value m p.2 := by omega
  classical
  refine ⟨⟨fun k => if k ∈ p.1.flatten ++ p.2.flatten then m k else 1, fun k => ?_, ?_⟩, noPol⟩
  · dsimp only
    split_ifs with hk
    · exact (hm k hk).1
    · exact le_rfl
  · have h4 : ∀ P : List (List ℕ), (∀ w ∈ P, ∀ k ∈ w, k ∈ p.1.flatten ++ p.2.flatten) →
        value (fun k => if k ∈ p.1.flatten ++ p.2.flatten then m k else 1) P = value m P := fun P hP => by
      unfold value
      refine congrArg List.sum (List.map_congr_left fun w hw => congrArg List.prod (List.map_congr_left fun k hk => ?_))
      exact if_pos (hP w hw k hk)
    rw [h4 p.1 fun w hw k hk => List.mem_append_left _ (List.mem_flatten.2 ⟨w, hw, hk⟩),
      h4 p.2 fun w hw k hk => List.mem_append_right _ (List.mem_flatten.2 ⟨w, hw, hk⟩), h3]

end Necessity

/-! ## An interpretation from a solution -/

section Sufficiency

/-- The functions for a solution `m`. -/
def expF (c : ℕ) (m : ℕ → ℕ) (K : ℕ) : Fns where
  o := c + 1
  z := c
  a x y := x + y
  b x y := x + y
  u
    | 0 => fun x => x * 2 ^ x
    | 1 => fun x => K * (x * x)
    | 2 => fun x => K * x
    | k + 3 => fun x => m k * x

variable {c K : ℕ} {m : ℕ → ℕ}

theorem expF_mono (hK : 1 ≤ K) (hm : ∀ k, 1 ≤ m k) : Mono (expF c m K) c where
  o := Nat.le_succ c
  z := le_rfl
  a x y hx _ := hx.trans (Nat.le_add_right x y)
  b x y hx _ := hx.trans (Nat.le_add_right x y)
  u s x hx := by
    match s with
    | 0 => exact hx.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num)))
    | 1 =>
      refine hx.trans ((Nat.le_mul_self x).trans (Nat.le_mul_of_pos_left _ hK))
    | 2 => exact hx.trans (Nat.le_mul_of_pos_left _ hK)
    | k + 3 => exact hx.trans (Nat.le_mul_of_pos_left _ (hm k))
  a_left x x' y _ _ h := Nat.add_lt_add_right h y
  a_right x y y' _ _ h := Nat.add_lt_add_left h x
  b_left x x' y _ _ h := Nat.add_lt_add_right h y
  b_right x y y' _ _ h := Nat.add_lt_add_left h x
  u_lt s x x' _ h := by
    match s with
    | 0 => exact Nat.mul_lt_mul_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) h.le) (Nat.pow_pos (by norm_num))
    | 1 => exact Nat.mul_lt_mul_of_pos_left (Nat.mul_self_lt_mul_self h) hK
    | 2 => exact Nat.mul_lt_mul_of_pos_left h hK
    | k + 3 => exact Nat.mul_lt_mul_of_pos_left h (hm k)

theorem expF_exp : IsExp2 (expF c m K).a ∧ IsExp2 (expF c m K).b ∧ ∀ s, IsExp ((expF c m K).u s) := by
  refine ⟨.add .fst .snd, .add .fst .snd, fun s => ?_⟩
  match s with
  | 0 => exact .mul .id (.pow (.const 2) .id)
  | 1 => exact .mul (.const K) (.mul .id .id)
  | 2 => exact .mul (.const K) .id
  | k + 3 => exact .mul (.const (m k)) .id

theorem expF_word (w : List ℕ) (v : ℕ) : (wordU w).val (expF c m K) v = (w.map m).prod * v := by
  induction w with
  | nil => exact (one_mul v).symm
  | cons k w ih =>
    show m k * (wordU w).val (expF c m K) v = _
    rw [ih, List.map_cons, List.prod_cons, mul_assoc]

theorem expF_pol (P : List (List ℕ)) (v : ℕ) : (polU P).val (expF c m K) v = (value m P + 1) * v := by
  induction P with
  | nil => exact ((congrArg (· * v) (show value m [] + 1 = 1 from rfl)).trans (one_mul v)).symm
  | cons w P ih =>
    show (wordU w).val (expF c m K) v + (polU P).val (expF c m K) v = _
    rw [ih, expF_word]
    simp only [value, List.map_cons, List.sum_cons]
    ring

theorem two_mul_le_two_pow {n : ℕ} (hn : 1 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    have : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
    omega

/-- The comparison of the first pair. -/
theorem expF_first (hK : 8 ≤ K) (y : ℕ) : K * (K * (y * 2 ^ y * (y * 2 ^ y))) ≤ K * y * 2 ^ (K * y) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ K by omega)
  have h1 : 1 ≤ k * y := Nat.mul_pos (by omega) hy
  have h2 : (2 + k) * y ≤ 2 ^ (k * y) := by
    refine le_trans ?_ (two_mul_le_two_pow h1)
    have : 2 * y ≤ k * y := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul]
    omega
  have h3 : 2 ^ ((2 + k) * y) = 2 ^ y * 2 ^ y * 2 ^ (k * y) := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  rw [h3]
  calc (2 + k) * ((2 + k) * (y * 2 ^ y * (y * 2 ^ y)))
      = (2 + k) * y * (2 ^ y * 2 ^ y) * ((2 + k) * y) := by ring
    _ ≤ (2 + k) * y * (2 ^ y * 2 ^ y) * 2 ^ (k * y) := Nat.mul_le_mul_left _ h2
    _ = (2 + k) * y * (2 ^ y * 2 ^ y * 2 ^ (k * y)) := by ring

/-- A sum decreases if the last summand decreases and no other summand increases. -/
theorem sval_add_lt {F : Fns} (hb : ∀ x y, F.b x y = x + y) {q : T1 × T1}
    (hq : ∀ v, q.2.val F v < q.1.val F v) : ∀ {ps : List (T1 × T1)},
      (∀ p ∈ ps, ∀ v, p.2.val F v ≤ p.1.val F v) → ∀ α : ℕ → ℕ,
        sval F (ps.map Prod.snd) q.2 α < sval F (ps.map Prod.fst) q.1 α
  | [], _, α => hq (α 0)
  | p :: ps, h, α => by
    show F.b (p.2.val F (α 0)) _ < F.b (p.1.val F (α 0)) _
    rw [hb, hb]
    exact Nat.add_lt_add_of_le_of_lt (h p List.mem_cons_self (α 0))
      (sval_add_lt hb hq (fun p hp => h p (List.mem_cons_of_mem _ hp)) fun i => α (i + 1))

/-- A solution in positive integers gives an exponential interpretation that orients the rule. -/
theorem expRule_of_solution (c : ℕ) {p : List (List ℕ) × List (List ℕ)} (h : SolvablePos ℕ p) :
    ∃ I : NatAlgebra (sig ℕ) c, I.Exponential ∧ I.Orients (expL p) (expR p) := by
  obtain ⟨m, hm, he⟩ := h
  set M := ((p.1.flatten ++ p.2.flatten).map m).prod
  have hM : 1 ≤ M := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    obtain ⟨k, _, hk⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
    exact absurd (hm k) (by omega)
  set K := 8 * M with hK_def
  have hK : 8 ≤ K := by omega
  have hF := expF_mono (c := c) (K := K) (m := m) (by omega) hm
  obtain ⟨h1, h2, h3⟩ := expF_exp (c := c) (K := K) (m := m)
  refine ⟨hF.alg, hF.alg_exponential h1 h2 h3, (hF.alg.orients_spine _ _ _ _).2 fun α _ => ?_⟩
  rw [hF.fns_alg]
  refine sval_add_lt (q := lastE) (fun x y => rfl) (fun v => ?_) ?_ α
  · show v + c < v + (c + 1)
    omega
  · simp only [expArgumentPairs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨fun v => expF_first hK v, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_,
      fun v => ?_, fun v => ?_⟩
    · show K * (K * (K * (v * v))) ≤ K * (K * v * (K * v))
      exact le_of_eq (by ring)
    · show v + v ≤ K * v
      have : 8 * v ≤ K * v := Nat.mul_le_mul_right _ hK
      omega
    · show v + v ≤ K * v
      have : 8 * v ≤ K * v := Nat.mul_le_mul_right _ hK
      omega
    · show (wordU (p.1.flatten ++ p.2.flatten)).val (expF c m K) v ≤ K * v
      rw [expF_word]
      exact Nat.mul_le_mul_right _ (by omega)
    · show v + v + v + v ≤ v + v + (v + v)
      omega
    · show v + (v + (v + v)) ≤ v + v + (v + v)
      omega
    · show (polU p.2).val (expF c m K) v ≤ (polU p.1).val (expF c m K) v
      rw [expF_pol, expF_pol, he]
    · show (polU p.1).val (expF c m K) v ≤ (polU p.2).val (expF c m K) v
      rw [expF_pol, expF_pol, he]

/-- An exponential interpretation orients the rule if and only if the equation has a solution in
positive integers. This is true for each domain of all natural numbers from `c` on. -/
theorem expRule_iff (c : ℕ) (p : List (List ℕ) × List (List ℕ)) :
    (∃ I : NatAlgebra (sig ℕ) c, I.Exponential ∧ I.Orients (expL p) (expR p)) ↔ SolvablePos ℕ p := by
  refine ⟨fun ⟨I, h1, h2⟩ => ?_, expRule_of_solution c⟩
  exact (solvable_and_growth I.mono_fns (h1 Op.a).two (h1 Op.b).two (fun s => (h1 (Op.u s)).one) p
    ((I.orients_spine _ _ _ _).1 h2)).1

/-- In each exponential interpretation that orients the rule, no polynomial gives the values of the
first unary function for all large arguments. So polynomials with natural coefficients do not orient the rule. -/
theorem expRule_not_polynomial {c : ℕ} (p : List (List ℕ) × List (List ℕ)) (I : NatAlgebra (sig ℕ) c)
    (h1 : I.Exponential) (h2 : I.Orients (expL p) (expR p)) : ¬ Pol (I.fns.u symP) :=
  (solvable_and_growth I.mono_fns (h1 Op.a).two (h1 Op.b).two (fun s => (h1 (Op.u s)).one) p
    ((I.orients_spine _ _ _ _).1 h2)).2

end Sufficiency

/-! ## The rule terminates -/

section Termination

/-- The value on the left is large in comparison with the value on the right. -/
def Gap (K x y : ℕ) : Prop := K * y + K + 1 ≤ x

theorem four_pow_ge (K : ℕ) : 2 * K + 1 ≤ 4 ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih => rw [pow_succ]; omega

/-- The binary function keeps the gap. -/
theorem Gap.step {K x y s t : ℕ} (h : Gap K x y) (hst : t + 2 ≤ (s + 2) ^ K) :
    Gap K ((s + 2) ^ (K * (x + 1))) ((t + 2) ^ (K * (y + 1))) := by
  have h1 : (t + 2) ^ (K * (y + 1)) ≤ (s + 2) ^ (K * (K * (y + 1))) := by
    rw [pow_mul (s + 2) K]
    exact Nat.pow_le_pow_left hst _
  have h2 : K * (K * (y + 1)) + K * 2 ≤ K * (x + 1) := by
    rw [← Nat.mul_add]
    refine Nat.mul_le_mul_left _ ?_
    unfold Gap at h
    rw [Nat.mul_add]
    omega
  have h3 : (s + 2) ^ (K * (K * (y + 1))) * 4 ^ K ≤ (s + 2) ^ (K * (x + 1)) := by
    calc (s + 2) ^ (K * (K * (y + 1))) * 4 ^ K
        ≤ (s + 2) ^ (K * (K * (y + 1))) * (s + 2) ^ (K * 2) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [mul_comm K 2, pow_mul]
          refine Nat.pow_le_pow_left ?_ K
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ (s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = (s + 2) ^ (K * (K * (y + 1)) + K * 2) := (pow_add _ _ _).symm
      _ ≤ (s + 2) ^ (K * (x + 1)) := Nat.pow_le_pow_right (by omega) h2
  have h4 : 1 ≤ (t + 2) ^ (K * (y + 1)) := Nat.pow_pos (by omega)
  have h5 := Nat.mul_le_mul h1 (four_pow_ge K)
  unfold Gap
  have h6 : (t + 2) ^ (K * (y + 1)) * (2 * K + 1) =
      K * (t + 2) ^ (K * (y + 1)) + K * (t + 2) ^ (K * (y + 1)) + (t + 2) ^ (K * (y + 1)) := by ring
  have h7 : K ≤ K * (t + 2) ^ (K * (y + 1)) := Nat.le_mul_of_pos_right _ h4
  omega

/-- The binary functions of the algebra. -/
def tA (x y : ℕ) : ℕ := (x + 1) * (y + 1)
def tB (K x y : ℕ) : ℕ := (x + 2) ^ (K * (y + 1))
/-- The function of the symbol `h`. -/
def tH (K x : ℕ) : ℕ := tA x x + tB K x x
/-- The iterate of a function at its own argument. -/
def tIt (f : ℕ → ℕ) (x : ℕ) : ℕ := f^[x] x
/-- The functions of the symbols `q` and `p`. -/
def tQ (K : ℕ) : ℕ → ℕ := tIt (tH K)
def tP (K : ℕ) : ℕ → ℕ := tIt fun x => tH K (tQ K x)

/-- The functions of the algebra. -/
def terF (K : ℕ) : Fns where
  o := 2 * K
  z := 0
  a := tA
  b := tB K
  u
    | 0 => tP K
    | 1 => tQ K
    | 2 => tH K
    | _ + 3 => fun x => x

theorem iterate_ge {f : ℕ → ℕ} (hf : ∀ x, x ≤ f x) (n x : ℕ) : x ≤ f^[n] x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih => exact (hf x).trans (ih (f x))

theorem iterate_le {f : ℕ → ℕ} (hf : ∀ x, x ≤ f x) {m n : ℕ} (h : m ≤ n) (x : ℕ) : f^[m] x ≤ f^[n] x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact iterate_ge hf k _

theorem tIt_strict {f : ℕ → ℕ} (h : StrictMono f) : StrictMono (tIt f) := by
  intro x y hxy
  exact lt_of_lt_of_le (h.iterate x hxy) (iterate_le (fun x => self_le_of_strictMono h x) hxy.le y)

/-- The iterate at a larger argument has room for one step in front and at least one more step. -/
theorem tIt_step {f g : ℕ → ℕ} (hf : StrictMono f) (hg : ∀ x, x + 1 ≤ g x) (y : ℕ) : f (tIt f y) ≤ tIt f (g y) := by
  show f (f^[y] y) ≤ f^[g y] (g y)
  rw [← Function.iterate_succ_apply' f y y]
  exact (iterate_le (fun x => self_le_of_strictMono hf x) (hg y) y).trans
    ((hf.iterate (g y)).monotone ((Nat.le_succ y).trans (hg y)))

theorem tH_strict (K : ℕ) : StrictMono (tH K) := by
  intro x y h
  refine Nat.add_lt_add_of_lt_of_le ?_ ?_
  · exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
  · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega)))

theorem tH_ge (K x : ℕ) : x + 1 ≤ tH K x :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos x)).trans (Nat.le_add_right _ _)

theorem terF_mono {K : ℕ} (hK : 1 ≤ K) : Mono (terF K) 0 where
  o := Nat.zero_le _
  z := le_rfl
  a _ _ _ _ := Nat.zero_le _
  b _ _ _ _ := Nat.zero_le _
  u _ _ _ := Nat.zero_le _
  a_left x x' y _ _ h := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos y)
  a_right x y y' _ _ h := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos x)
  b_left x x' y _ _ h := Nat.pow_lt_pow_left (by omega) (Nat.mul_pos hK (Nat.succ_pos y)).ne'
  b_right x y y' _ _ h := Nat.pow_lt_pow_right (by omega) (Nat.mul_lt_mul_of_pos_left (by omega) hK)
  u_lt s x x' _ h := by
    match s with
    | 0 => exact tIt_strict ((tH_strict K).comp (tIt_strict (tH_strict K))) h
    | 1 => exact tIt_strict (tH_strict K) h
    | 2 => exact tH_strict K h
    | _ + 3 => exact h

/-- The number of leaves of a term. -/
def T1.leaves : T1 → ℕ
  | .x => 1
  | .o => 1
  | .z => 1
  | .u _ t => t.leaves
  | .a s t => s.leaves + t.leaves
  | .b s t => s.leaves + t.leaves

/-- The term has no constant, no symbol `b` and no special unary symbol. -/
def T1.Plain : T1 → Prop
  | .x => True
  | .o => False
  | .z => False
  | .u s t => 3 ≤ s ∧ t.Plain
  | .a s t => s.Plain ∧ t.Plain
  | .b _ _ => False

theorem plain_bound (K : ℕ) (v : ℕ) (t : T1) (ht : t.Plain) : t.val (terF K) v + 2 ≤ (v + 2) ^ t.leaves := by
  induction t with
  | x => exact (pow_one _).ge
  | o => exact ht.elim
  | z => exact ht.elim
  | u s t ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht.1
    exact ih ht.2
  | a s t h1 h2 =>
    show (s.val (terF K) v + 1) * (t.val (terF K) v + 1) + 2 ≤ (v + 2) ^ (s.leaves + t.leaves)
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul (h1 ht.1) (h2 ht.2))
    nlinarith [Nat.zero_le (s.val (terF K) v), Nat.zero_le (t.val (terF K) v)]
  | b s t => exact ht.elim

theorem plain_wordU (w : List ℕ) : (wordU w).Plain ∧ (wordU w).leaves = 1 := by
  induction w with
  | nil => exact ⟨trivial, rfl⟩
  | cons k w ih => exact ⟨⟨Nat.le_add_left 3 k, ih.1⟩, ih.2⟩

theorem plain_polU (P : List (List ℕ)) : (polU P).Plain ∧ (polU P).leaves = P.length + 1 := by
  induction P with
  | nil => exact ⟨trivial, rfl⟩
  | cons w P ih =>
    refine ⟨⟨(plain_wordU w).1, ih.1⟩, ?_⟩
    show (wordU w).leaves + (polU P).leaves = _
    rw [(plain_wordU w).2, ih.2, List.length_cons]
    omega

theorem terF_word (K : ℕ) (w : List ℕ) (v : ℕ) : (wordU w).val (terF K) v = v := by
  induction w with
  | nil => rfl
  | cons k w ih => exact ih

/-- The lists keep the gap. -/
theorem sval_gap {K : ℕ} {q : T1 × T1} (hq : ∀ v, Gap K (q.1.val (terF K) v) (q.2.val (terF K) v)) :
    ∀ {ps : List (T1 × T1)}, (∀ p ∈ ps, ∀ v, p.2.val (terF K) v + 2 ≤ (p.1.val (terF K) v + 2) ^ K) →
      ∀ α : ℕ → ℕ, Gap K (sval (terF K) (ps.map Prod.fst) q.1 α) (sval (terF K) (ps.map Prod.snd) q.2 α)
  | [], _, α => hq (α 0)
  | p :: _, h, α => Gap.step (sval_gap hq (fun p hp => h p (List.mem_cons_of_mem _ hp)) fun i => α (i + 1))
      (h p List.mem_cons_self (α 0))

/-- Some algebra on the natural numbers orients the rule of each pair of polynomials. -/
theorem expRule_oriented (p : List (List ℕ) × List (List ℕ)) :
    ∃ I : NatAlgebra (sig ℕ) 0, I.Orients (expL p) (expR p) := by
  set K := 4 + p.1.length + p.2.length with hK_def
  have hK : 1 ≤ K := by omega
  refine ⟨(terF_mono hK).alg, ((terF_mono hK).alg.orients_spine _ _ _ _).2 fun α _ => ?_⟩
  rw [(terF_mono hK).fns_alg]
  have key : ∀ v, Gap K (lastE.1.val (terF K) v) (lastE.2.val (terF K) v) := fun v => by
    show K * ((v + 1) * (0 + 1)) + K + 1 ≤ (v + 1) * (2 * K + 1)
    have h0 : K * ((v + 1) * (0 + 1)) = K * (v + 1) := by rw [zero_add, mul_one]
    have h1 : (v + 1) * (2 * K + 1) = K * (v + 1) + K * v + K + v + 1 := by ring
    rw [h0, h1]
    omega
  have weak : ∀ {x y : ℕ}, x ≤ y → x + 2 ≤ (y + 2) ^ K := fun h =>
    (Nat.add_le_add_right h 2).trans (Nat.le_self_pow (by omega) _)
  have plain : ∀ {s t : T1}, s.Full → t.Plain → t.leaves ≤ K → ∀ v,
      t.val (terF K) v + 2 ≤ (s.val (terF K) v + 2) ^ K := fun {s t} hs ht hl v =>
    (plain_bound K v t ht).trans ((Nat.pow_le_pow_left (Nat.add_le_add_right
      ((terF_mono hK).val_ge hs (Nat.zero_le v)) 2) _).trans (Nat.pow_le_pow_right (by omega) hl))
  have h1 := sval_gap key (ps := expArgumentPairs p) ?_ α
  · unfold Gap at h1
    have h2 : sval (terF K) ((expArgumentPairs p).map Prod.snd) lastE.2 α ≤
        K * sval (terF K) ((expArgumentPairs p).map Prod.snd) lastE.2 α := Nat.le_mul_of_pos_left _ hK
    omega
  · simp only [expArgumentPairs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨fun v => weak ?_, fun v => weak ?_, fun v => weak ?_, fun v => weak ?_, fun v => weak ?_,
      plain trivial ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ (show 4 ≤ K by omega),
      plain trivial ⟨trivial, trivial, trivial, trivial⟩ (show 4 ≤ K by omega),
      plain (full_polU _) (plain_polU _).1 (by rw [(plain_polU _).2]; omega),
      plain (full_polU _) (plain_polU _).1 (by rw [(plain_polU _).2]; omega)⟩
    · exact tIt_step ((tH_strict K).comp (tIt_strict (tH_strict K))) (tH_ge K) v
    · show tH K (tH K (tIt (tH K) v)) ≤ tIt (tH K) (tH K v)
      have h2 := tH_strict K
      have h3 : tH K (tH K ((tH K)^[v] v)) = (tH K)^[v + 1] (tH K v) := by
        rw [Function.iterate_succ_apply', ← Function.iterate_succ_apply (tH K) v v, Function.iterate_succ_apply']
      show tH K (tH K ((tH K)^[v] v)) ≤ (tH K)^[tH K v] (tH K v)
      rw [h3]
      exact iterate_le (fun x => self_le_of_strictMono h2 x) (tH_ge K v) _
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
    · show (wordU (p.1.flatten ++ p.2.flatten)).val (terF K) v ≤ tH K v
      rw [terF_word]
      exact (Nat.le_succ v).trans (tH_ge K v)

/-- The rule of each pair of polynomials terminates. -/
theorem expRule_terminates (Y : Type) (p : List (List ℕ) × List (List ℕ)) :
    WellFounded fun t' t : Term (sig ℕ) Y => RuleStep (expL p) (expR p) t t' := by
  obtain ⟨I, h⟩ := expRule_oriented p
  exact I.terminates h

end Termination

/-! ## The reduction -/

section Reduction

theorem cod_wordU (w : List ℕ) (k : ℕ) :
    (wordU w).cod k = (w.map symV).map (fun s => 2 * s + 4) ++ [2 * k + 5] := by
  induction w with
  | nil => rfl
  | cons j w ih => exact congrArg (List.cons (2 * symV j + 4)) ih

theorem cod_polU (P : List (List ℕ)) (k : ℕ) :
    (polU P).cod k = ((P.map (List.map symV)).flatMap fun w => entry w k) ++ [2 * k + 5] := by
  induction P with
  | nil => rfl
  | cons w P ih =>
    show 2 :: ((wordU w).cod k ++ (polU P).cod k) = _
    rw [ih, cod_wordU, List.map_cons, List.flatMap_cons, entry]
    simp only [List.cons_append, List.append_assoc]

theorem symV_primrec : Primrec symV := Primrec.nat_add.comp Primrec.id (Primrec.const 3)

theorem cod_polU_primrec {β : Type} [Primcodable β] {f : β → List (List ℕ)} (hf : Primrec f) (k : ℕ) :
    Primrec fun i => (polU (f i)).cod k := by
  have h1 : Primrec fun i => (f i).map (List.map symV) :=
    Primrec.list_map hf (Primrec.list_map Primrec.snd (symV_primrec.comp Primrec.snd).to₂).to₂
  exact (Primrec.list_append.comp (words_primrec h1 (Primrec.const k)) (Primrec.const [2 * k + 5])).of_eq
    fun i => (cod_polU (f i) k).symm

theorem cod_wordU_primrec {β : Type} [Primcodable β] {f : β → List ℕ} (hf : Primrec f) (k : ℕ) :
    Primrec fun i => (wordU (f i)).cod k := by
  have h1 : Primrec fun i => ((f i).map symV).map fun s => 2 * s + 4 :=
    Primrec.list_map (Primrec.list_map hf (symV_primrec.comp Primrec.snd).to₂)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 4)).to₂
  exact (Primrec.list_append.comp h1 (Primrec.const [2 * k + 5])).of_eq fun i => (cod_wordU (f i) k).symm

/-- The code of the rule. -/
def expCode (p : List (List ℕ) × List (List ℕ)) : List ℕ × List ℕ := (code (expL p), code (expR p))

/-- The map from two polynomials to the code of the rule is primitive recursive. -/
theorem expCode_primrec : Primrec expCode := by
  have k0 : ∀ (t : T1) (k : ℕ), Primrec fun _ : List (List ℕ) × List (List ℕ) => t.cod k := fun t k =>
    Primrec.const (t.cod k)
  have h1 : ∀ k, Primrec fun p : List (List ℕ) × List (List ℕ) => (polU p.1).cod k := cod_polU_primrec Primrec.fst
  have h2 : ∀ k, Primrec fun p : List (List ℕ) × List (List ℕ) => (polU p.2).cod k := cod_polU_primrec Primrec.snd
  have h3 : ∀ k, Primrec fun p : List (List ℕ) × List (List ℕ) => (wordU (p.1.flatten ++ p.2.flatten)).cod k :=
    cod_wordU_primrec (Primrec.list_append.comp (Primrec.list_flatten.comp Primrec.fst)
      (Primrec.list_flatten.comp Primrec.snd))
  have hL := spine_primrec (g := fun _ : List (List ℕ) × List (List ℕ) => lastE.1) (k0 _)
    [fun _ => .u symP (.u symH .x), fun _ => .u symQ (.u symH .x), fun _ => .u symH .x, fun _ => .u symH .x,
      fun _ => .u symH .x, fun _ => .a dblX dblX, fun _ => .a dblX dblX, fun p => polU p.1, fun p => polU p.2]
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨k0 _, k0 _, k0 _, k0 _, k0 _, k0 _, k0 _, h1, h2⟩) 0
  have hR := spine_primrec (g := fun _ : List (List ℕ) × List (List ℕ) => lastE.2) (k0 _)
    [fun _ => .u symH (.u symQ (.u symP .x)), fun _ => .u symH (.u symH (.u symQ .x)), fun _ => dblX,
      fun _ => .b .x .x, fun p => wordU (p.1.flatten ++ p.2.flatten), fun _ => .a (.a dblX .x) .x,
      fun _ => .a .x (.a .x dblX), fun p => polU p.2, fun p => polU p.1]
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨k0 _, k0 _, k0 _, k0 _, h3, k0 _, k0 _, h2, h1⟩) 0
  exact Primrec.pair hL hR

/-- The code of one rewrite rule that an exponential interpretation on the natural numbers from `c` on
orients. -/
def ExpTermOrientable (c : ℕ) (x : List ℕ × List ℕ) : Prop :=
  ∃ l r : Term (sig ℕ) ℕ, code l = x.1 ∧ code r = x.2 ∧
    ∃ I : NatAlgebra (sig ℕ) c, I.Exponential ∧ I.Orients l r

/-- The code of one rewrite rule that terminates. -/
def TermTerminates (x : List ℕ × List ℕ) : Prop :=
  ∃ l r : Term (sig ℕ) ℕ, code l = x.1 ∧ code r = x.2 ∧ WellFounded fun t' t : Term (sig ℕ) ℕ => RuleStep l r t t'

/-- A computable map takes each pair of polynomials to a terminating rewrite rule, and an exponential
interpretation orients the rule if and only if `P = Q` has a solution in positive integers. -/
theorem solvablePos_reduces_expTerm (c : ℕ) : Computable expCode ∧ (∀ p, TermTerminates (expCode p)) ∧
    ∀ p, SolvablePos ℕ p ↔ ExpTermOrientable c (expCode p) := by
  refine ⟨expCode_primrec.to_comp, fun p => ⟨_, _, rfl, rfl, expRule_terminates ℕ p⟩, fun p =>
    ⟨fun h => ⟨_, _, rfl, rfl, (expRule_iff c p).2 h⟩, ?_⟩⟩
  rintro ⟨l, r, hl, hr, h⟩
  have h1 := code_injective hl
  have h2 := code_injective hr
  subst h1 h2
  exact (expRule_iff c p).1 h

/-- **The theorem for one term rule.** The hypothesis is Matiyasevich's theorem. Under it, no algorithm decides
if an exponential interpretation orients a given term rewrite rule. -/
theorem not_computable_expTerm (matiyasevich : ¬ ComputablePred (SolvablePos ℕ)) (c : ℕ) :
    ¬ ComputablePred (ExpTermOrientable c) := fun h =>
  matiyasevich (ComputablePred.computable_of_manyOneReducible
    ⟨expCode, (solvablePos_reduces_expTerm c).1, (solvablePos_reduces_expTerm c).2.2⟩ h)

/-- **The theorem for one terminating term rule.** Under Matiyasevich's theorem no computable function gives the
right answer on every terminating term rewrite rule. -/
theorem not_computable_expTerm_terminating (matiyasevich : ¬ ComputablePred (SolvablePos ℕ)) (c : ℕ) :
    ¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧
      ∀ x, TermTerminates x → (f x = true ↔ ExpTermOrientable c x) := by
  rintro ⟨f, hf, h⟩
  obtain ⟨h1, h2, h3⟩ := solvablePos_reduces_expTerm c
  refine matiyasevich (ComputablePred.computable_iff.2 ⟨fun p => f (expCode p), hf.comp h1, ?_⟩)
  funext p
  exact propext ((h3 p).trans (h _ (h2 p)).symm)

end Reduction

end ObservationBoundary.Meta.MatrixTermination
