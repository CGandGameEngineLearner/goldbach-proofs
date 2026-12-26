import Conjectures.Bsd.UpperSsFlatsBarrierV3.G01BillEnergyRates
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelCube

/-!
`Press/Geo` Track G02: `Motion`, `Shrink`, `ShrinkRoutes`, `Discount`, `ShrinkMove`.
Inlines the ~30L `Euc.Tools` CAT midpoint helper lemmas (`d_mid`/`d_tri`/`d_comm`/`d_nn`).
Verbatim port of
`OAI/NumberTheory/HeckeWeil/Flats/Press/Geo/{Motion,Shrink,ShrinkRoutes,Discount,ShrinkMove}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3.Press.Geo.Shrink

open scoped Classical BigOperators
open Finset Filter
open Conjectures.Bsd.UpperSsFlatsBarrierV3.Press
open Conjectures.Bsd.UpperSsFlatsBarrierV3.Press.Geo
open ErhDzBsd.NumberTheory.Transcendence.Tensor.WireGeometry
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

/-! ## 0. Inlined `Euc.Tools` midpoint lemmas -/

section EucToolsSec

private lemma d_wl (hLaws : Laws) {S : Type} (p : Price ℚ S) : WireLaws p.d :=
  hLaws.wirelaws (Rat.castHom ℂ) p

private lemma d_comm (hLaws : Laws) {S : Type} (p : Price ℚ S) (x y : S) : p.d x y = p.d y x :=
  (d_wl hLaws p).comm x y

private lemma d_self (hLaws : Laws) {S : Type} (p : Price ℚ S) (x : S) : p.d x x = 0 :=
  (d_wl hLaws p).self x

private lemma d_tri (hLaws : Laws) {S : Type} (p : Price ℚ S) (x y z : S) :
    p.d x z ≤ p.d x y + p.d y z :=
  (d_wl hLaws p).triangle x y z

private lemma d_nn (hLaws : Laws) {S : Type} (p : Price ℚ S) (x y : S) : 0 ≤ p.d x y := by
  linarith [d_tri hLaws p x y x, d_comm hLaws p x y, d_self hLaws p x]

private lemma d_cmp (hLaws : Laws) {S : Type} (p : Price ℚ S) {a b c : S} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : Between p.d a b c t) (z : S) :
    p.d c z ^ 2 ≤ (1 - t) * p.d a z ^ 2 + t * p.d b z ^ 2 - t * (1 - t) * p.d a b ^ 2 := by
  have : Laws := hLaws
  have : Geometry ℚ := geometry (Rat.castHom ℂ)
  let q : Price ℚ (Fin 4) := p.pull ![a, b, c, z]
  simpa [q] using (family ℚ).cat (d := q.d) ⟨q, rfl⟩ ht (x := 0) (y := 1) (o := 2)
    (by simpa [q, Between] using h) 3

private lemma d_mid (hLaws : Laws) {S : Type} (p : Price ℚ S) {a b c : S}
    (h : Between p.d a b c (1 / 2)) (z : S) :
    4 * p.d c z ^ 2 + p.d a b ^ 2 ≤ 2 * (p.d a z ^ 2 + p.d b z ^ 2) := by
  linarith [d_cmp hLaws p (by constructor <;> norm_num) h z]

end EucToolsSec

/-! ## 1. Motion (`Press/Geo/Motion.lean`) -/

section MotionSec

variable {I D : Type} [Fintype D]

def moved (d : Option D) : ℝ := d.elim 0 fun _ => 1

/--
At most a quarter marked for motion; at least an eighth times
each direction's share marked with that direction (if total forecast positive).
-/
structure FairMotion (s : Finset I) (μ : D → ℝ) (m : I → Option D) : Prop where
  few : (∑ i ∈ s, moved (m i)) ≤ s.card / 4
  enough (w : Option D → ℝ) (wn : ∀ a, 0 ≤ w a) (wnone : w none = 0) :
    (s.card : ℝ) / 8 * (∑ d, μ d * w (some d)) ≤
      (∑ d, μ d) * ∑ i ∈ s, w (m i)

lemma realization (s : Finset I) (n : D → ℕ) (h : (∑ d, n d) ≤ s.card) :
    ∃ m : I → Option D, ∀ w : Option D → ℝ, w none = 0 →
      (∑ i ∈ s, w (m i)) = ∑ d, n d * w (some d) := by
  let e : s ≃ (Σ d, Fin (n d)) ⊕ Fin (s.card - ∑ d, n d) :=
    Fintype.equivOfCardEq (by simp; omega)
  let read : (Σ d, Fin (n d)) ⊕ Fin (s.card - ∑ d, n d) → Option D :=
    Sum.elim (fun d => some (Sigma.fst d)) (fun _ => none)
  refine ⟨fun i => if h : i ∈ s then read (e ⟨i, h⟩) else none, ?_⟩
  intro w hw
  rw [← sum_attach]
  simpa [read, hw, Fintype.sum_sigma] using Equiv.sum_comp e (w ∘ read)

lemma exists_motion (s : Finset I) (μ : D → ℝ)
    (size : 8 * Fintype.card D ≤ s.card) (μn : ∀ d, 0 ≤ μ d) :
    ∃ m, FairMotion s μ m := by
  rcases (sum_nonneg (s := univ) (fun d _ => μn d)).eq_or_lt with h | h
  · have hz := (sum_eq_zero_iff_of_nonneg (fun d _ => μn d)).mp h.symm
    simp only [mem_univ, true_implies] at hz
    refine ⟨fun _ => none, ?_, ?_⟩
    · simp [moved]; exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    · simp [hz]
  let n (d) := ⌈s.card / 8 * μ d / (∑ d, μ d)⌉₊
  have few : (∑ d, (n d : ℝ)) ≤ s.card / 4 := by
    calc
      _ ≤ ∑ d, (s.card / 8 * μ d / (∑ d, μ d) + 1) :=
        sum_le_sum fun d _ => (Nat.ceil_lt_add_one (by have := μn d; positivity)).le
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_div, ← mul_sum, mul_div_cancel_right₀ _ h.ne',
          sum_const, card_univ, nsmul_eq_mul]
        have : (8 : ℝ) * Fintype.card D ≤ s.card := by exact_mod_cast size
        linarith
  obtain ⟨m, eq⟩ := realization s n (by
    exact_mod_cast few.trans (div_le_self (by positivity) (by norm_num)))
  refine ⟨m, ?_, ?_⟩
  · rw [eq _ rfl]
    simpa [moved] using few
  · intro w wn w0
    rw [eq w w0, mul_sum, mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (wn _)
    rw [← div_le_iff₀' h]
    exact Nat.le_ceil _

/-- Choose motion labels from local forecasts. -/
def paint (s : Finset I) (μ : D → ℝ) : I → Option D :=
  Classical.epsilon (FairMotion s μ)

lemma painted {s : Finset I} {μ : D → ℝ}
    (size : 8 * Fintype.card D ≤ s.card) (μn : ∀ d, 0 ≤ μ d) :
    FairMotion s μ (paint s μ) :=
  Classical.epsilon_spec (exists_motion s μ size μn)

/--
Cost per outgoing direction and motion labels of both ends. `w x`
is a universal discount when source has label `x`. And if labeling by
`d` doesn't get much discount, stationary-to-stationary along `d` does.
-/
structure Cost (D : Type) where
  c : D → Option D → Option D → ℝ
  w : Option D → ℝ
  interval d x y : c d x y ∈ Set.Icc 0 1
  wn x : 0 ≤ w x
  wnone : w none = 0
  bonus d x y : c d x y + w x ≤ 1
  stationary d : c d none none ≤ 1 - 8 * (1 - rate) + w (some d)

variable (C : Cost D)

omit [Fintype D] in
/-- Per direction, savings from `w` and from stationary-to-stationary. -/
lemma Cost.segment (s : Finset I) (d : D) (x y : I → Option D)
    (fx : (∑ i ∈ s, moved (x i)) ≤ s.card / 4)
    (fy : (∑ i ∈ s, moved (y i)) ≤ s.card / 4) :
    (∑ i ∈ s, (C.c d (x i) (y i) - rate)) ≤
      s.card / 8 * C.w (some d) - (∑ i ∈ s, C.w (x i)) := by
  let r := 1 - C.c d none none
  have rn : 0 ≤ r := sub_nonneg.mpr (C.interval d none none).2
  -- Stationary discount `r` usable on at least half the packets
  -- (by few movers on both sides).
  have point (a b : Option D) :
      C.c d a b - rate ≤ 1 - rate - (1 - moved a - moved b) * r - C.w a := by
    cases a <;> cases b
    · simp [moved, r, C.wnone]
    all_goals
      refine le_trans (sub_le_sub_right ((le_sub_iff_add_le).mpr (C.bonus ..)) _) ?_
      norm_num [moved]
      linarith
  refine (sum_le_sum (fun i _ => point (x i) (y i))).trans ?_
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, ← sum_mul,
    sum_sub_distrib, sum_sub_distrib, sum_const]
  simp only [nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (C.stationary d) (Nat.cast_nonneg s.card)
  linarith only [h, mul_le_mul_of_nonneg_right fx rn, mul_le_mul_of_nonneg_right fy rn,
    mul_nonneg (Nat.cast_nonneg s.card) rn]

/-- Total price at most `rate` times volume, plus forecast error term. -/
lemma match_price (s : Finset I) (μ : D → ℝ) (x : I → Option D)
    (y : D → I → Option D) (μn : ∀ d, 0 ≤ μ d) (fx : FairMotion s μ x)
    (fy : ∀ d, (∑ i ∈ s, moved (y d i)) ≤ s.card / 4)
    (W : D → I → ℝ) (δ : ℝ) (error : ∀ d, ∀ i ∈ s, |W d i - μ d| ≤ δ) :
    (∑ d, ∑ i ∈ s, W d i * (C.c d (x i) (y d i) - rate)) ≤
      Fintype.card D * (s.card : ℝ) * δ := by
  have per (d : D) :
      (∑ i ∈ s, W d i * (C.c d (x i) (y d i) - rate)) ≤
        (μ d * C.w (some d) * (s.card / 8) - μ d * (∑ i ∈ s, C.w (x i))) +
        s.card * δ := by
    calc
      _ ≤ ∑ i ∈ s, (μ d * (C.c d (x i) (y d i) - rate) + δ) := by
        refine sum_le_sum fun i hi => ?_
        rw [← sub_le_iff_le_add', ← sub_mul]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (error d i hi)
        obtain ⟨h, j⟩ := C.interval d (x i) (y d i)
        unfold rate
        rw [abs_le]; constructor <;> linarith
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_left (C.segment s d x (y d) fx.few (fy d)) (μn d)]
  -- Enough movers to cover the stationary-discount deficits.
  refine (sum_le_sum (fun d _ => per d)).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, sum_const, nsmul_eq_mul, card_univ]
  linarith only [fx.enough C.w C.wn C.wnone]

end MotionSec

/-! ## 2. Shrink (`Press/Geo/Shrink.lean`) -/

section ShrinkSec

abbrev Site (D : Type) := Option D × Option D
abbrev Edge (D : Type) := Site D × Site D

variable {k : ℕ} {D B Y : Type}

/--
Placement path. `(none, x)`: for bodies with motion label `x`.
`(some d, y)`: outgoing exits for cables to neighbor in direction `d`
and motion label `y` there.
-/
def place (m : Bool) (a : Site D) : List (Port D) :=
  (a.1.toList ++ if m then a.2.toList else []).map (fun d => (d, false))

def center : Site D := (none, none)

lemma still m : place m (center (D := D)) = [] := by cases m <;> rfl

lemma place_dest m d j :
    place m (some d, j) = (d, false) :: place m (none, (j : Option D)) := rfl

def endpt (e : Edge D) (t : Bool) : Site D := if t then e.2 else e.1

/-- Identical placement path in either mode merits half cap. -/
def cap (e : Edge D) : ℚ :=
  if ∃ m, place m e.1 = place m e.2 then 1 / 2 else 1

variable (D) [Fintype D] [Nonempty D]

def market : Market where
  S := alphabet (Site D)
  A := alphabet (Edge D)
  endpt := endpt
  cost := cap
  pos _ := by unfold cap; split <;> norm_num
  size := by
    change 2 ≤ Fintype.card (Site D)
    have := Fintype.card_pos (α := D)
    simp only [Fintype.card_prod, Fintype.card_option]
    nlinarith
  connected x _ h step y := step (x, y) h
  ε := epsilon
  εpos := epsPos

abbrev H := Bool × Edge D

-- Tags: old cable (outgoing site and original slot) or supply (edge).
def shape (k : ℕ) : Shape where
  market := market D
  R := alphabet Unit
  L := alphabet Unit
  C := alphabet (Site D)
  T := alphabet ((Site D × Vec k) ⊕ (Edge D))

variable {D}

def undo (l : List (Port D)) := l.reverse.map rev

/-- From placement of one site to placement of another at the same box. -/
def path (h : H D) := undo (place h.1 h.2.1) ++ place h.1 h.2.2

def here : H D := (false, center, center)

def nextD (d : D) : H D := (false, center, some d, none)

/-- Scale forecasts by packet size so each head has this approximate volume. -/
def forecast (u : ℕ) (μ : Port D → ℝ) (d : D) := 2 ^ u * μ (d, false)

variable (u : ℕ) (w : Window k D (H D))

/-- Motion label (for slot `i` at location given by `h`). -/
def label (h : H D) (i : Vec k) : Option D :=
  paint (heads k u) (forecast u (w.μ h)) (top u i)

def offset (d : Port D) (i : Vec k) : Vec k :=
  w.shift here d + i

def own (i : Vec k) : Site D := (none, label u w here i)

/-- Look up motion label at neighbor, translating slot. -/
def dest (i : Vec k) (d : D) : Site D :=
  (some d, label u w (nextD d) (offset w (d, false) i))

/-- Supply emits when placement paths differ. -/
def emit (m : Bool) (e : Edge D) : Option (Edge D) :=
  if place m e.1 = place m e.2 then none else some e

def rule : Local (shape D k) k D (Edge D) (H D) where
  layout _ := {
    active := fun _ => true
    body := own u w
    exit := fun i d => if d.2 then own u w i else dest u w i d.1
  }
  owner _ := ()
  -- Follow edge in either orientation.
  dart m _ d := ((m, endpt d.1 d.2, endpt d.1 (!d.2)), ())
  -- In slot `a`, pull that site by walking back along its placement path.
  pull m _ a := ((m, a, center), (), a)
  routes m _ := {
    old := fun i d =>
      (none, Sum.inl (if d.2 then ((some d.1, label u w here i), offset w d i)
        else (dest u w i d.1, i)))
    supply := fun e => (emit m e, Sum.inr e)
  }

def stencil : Stencil (shape D k) k D (Edge D) where
  H := alphabet (H D)
  path := path
  rule := rule u

variable [Fintype B] [Fintype Y] [AddCommGroup Y]

abbrev win (f : Fabric D B (Y × Vec k)) (b : B) : Window k D (H D) :=
  (stencil u).window f b

def pattern (f : Fabric D B (Y × Vec k)) :=
  (stencil u).pattern f

lemma slots_all (f : Fabric D B (Y × Vec k)) b :
    slots (pattern u f) b = univ := by
  change ({ _i : Vec k | true = true } : Finset _) = _
  simp

lemma here_mean (f : Fabric D B (Y × Vec k)) b :
    (win u f b).μ here = f.mean b := rfl

lemma next_mean (f : Fabric D B (Y × Vec k)) b d :
    (win u f b).μ (nextD d) = f.mean (f.graph.dart b (d, false)).1 := rfl

lemma charge (f : Fabric D B (Y × Vec k)) b e :
    routed (((pattern u f).plan false).routes b) e +
    routed (((pattern u f).plan true).routes b) e ≤ 2 * (cap e : ℝ) := by
  change (if (emit false e).isSome then (1 : ℝ) else 0) +
    (if (emit true e).isSome then (1 : ℝ) else 0) ≤ _
  by_cases h₀ : place false e.1 = place false e.2 <;>
    by_cases h₁ : place true e.1 = place true e.2 <;>
    norm_num [emit, cap, h₀, h₁, Option.isSome]

lemma count (f : Fabric D B (Y × Vec k)) :
    N f (pattern u f) * 2 ^ k = (f.n : ℝ) := by
  simp only [N, occ, Busy, slots_all, univ_nonempty, and_true]
  change (∑ z : (B × Unit) × Y, if f.live z.1.1 then (1 : ℝ) else 0) * _ = _
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  simp [Fabric.n]
  ring

end ShrinkSec

/-! ## 3. ShrinkRoutes (`Press/Geo/ShrinkRoutes.lean`) -/

section ShrinkRoutesSec

variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Nonempty D] [Fintype B] [Fintype Y] [AddCommGroup Y]
  (u : ℕ) (f : Fabric D B (Y × Vec k)) (good : f.Good) (m : Bool)

-- Both boxes and cells indexed by position (forget packet slot).
abbrev Position (B Y : Type) := (B × Unit) × Y

def forget (z : B × Y × Vec k) : Position B Y := ((z.1, ()), z.2.1)

/-- Walk at position level. -/
def go (l : List (Port D)) (z : Position B Y) : Position B Y :=
  let res := f.graph.walk l (z.1.1, 0)
  ((res.1, ()), res.2.1 + z.2)

section
omit [Fintype D] [Nonempty D] [Fintype B] [Fintype Y]

lemma translate (l : List (Port D)) (b : B) (x y : Y × Vec k) :
    f.graph.walk l (b, x + y) =
      ((f.graph.walk l (b, x)).1, (f.graph.walk l (b, x)).2 + y) := by
  induction l generalizing b x with
  | nil => rfl
  | cons p l ih => simp [Frame.walk, Frame.send, ← add_assoc, ih]

lemma go_forget (z : B × Y × Vec k) (l) :
    go f l (forget z) = forget (f.graph.walk l z) := by
  have h := translate f l z.1 0 z.2
  rw [zero_add, Prod.eta] at h
  rw [h]
  rfl

lemma go_cons (z : B × Y × Vec k) (p l) :
    go f (p :: l) (forget z) = go f l (forget (f.graph.send p z)) := by
  rw [go_forget, go_forget]; rfl

omit [AddCommGroup Y] in
lemma all_forget (k : ℕ) (z : Position B Y) :
    ∃ y : B × Y × Vec k, forget y = z :=
  ⟨(z.1.1, z.2, 0), rfl⟩

lemma go_nil z : go f [] z = z := by
  obtain ⟨_, rfl⟩ := all_forget k z
  rw [go_forget]; rfl

lemma go_append l r z : go f (l ++ r) z = go f r (go f l z) := by
  induction l generalizing z with
  | nil => rw [go_nil, List.nil_append]
  | cons p l ih =>
    obtain ⟨_, rfl⟩ := all_forget k z
    rw [List.cons_append, go_cons, go_cons, ih]

include good in
lemma back l z : go f (undo l) (go f l z) = z := by
  induction l generalizing z with
  | nil => simp [undo, go_nil]
  | cons p l ih =>
    obtain ⟨_, rfl⟩ := all_forget k z
    rw [show undo (p :: l) = undo l ++ [rev p] by simp [undo],
      go_cons, go_append, ih, go_cons, good.1, go_nil]

include good in
lemma forth l z : go f l (go f (undo l) z) = z := by
  have eq : undo (undo l) = l := by simp [undo, ← List.map_reverse, Function.comp_def]
  simpa only [eq] using back f good (undo l) z

end

lemma dart (e : Edge D) (t : Bool) (z : Position B Y) :
    ((pattern u f).plan m).graph.send (e, t) z =
      go f (place m (endpt e (!t))) (go f (undo (place m (endpt e t))) z) := by
  change go f (undo (place m (endpt e t)) ++ place m (endpt e (!t))) z = _
  rw [go_append]

/-- Cell location of a box site. -/
def host (z : Position B Y) (a : Site D) : Position B Y :=
  go f (place m a) z

lemma pull (z : Position B Y) (a : Site D) : ((pattern u f).plan m).pullNode (z, a) =
    (go f (undo (place m a)) z, a) := by
  change (go f (undo (place m a) ++ place m center) z, a) = _
  rw [still, List.append_nil]

section
include good

lemma graph_good : ((pattern u f).plan m).graph.Good := by
  rintro ⟨e, t⟩ z
  let z' : Position B Y := z
  change ((pattern u f).plan m).graph.send (e, !t)
    (((pattern u f).plan m).graph.send (e, t) z') = z'
  rw [dart, dart, Bool.not_not, back f good, forth f good]

lemma bij : Function.Bijective ((pattern u f).plan m).pullNode := by
  exact (Equiv.mk ((pattern u f).plan m).pullNode
    (fun z => (host f m z.1 z.2, z.2))
    (by
      rintro ⟨z, a⟩
      let z' : Position B Y := z
      let a' : Site D := a
      change (host f m (((pattern u f).plan m).pullNode (z', a')).1 a', a') = (z', a')
      rw [pull, host, forth f good])
    (by
      rintro ⟨z, a⟩
      let z' : Position B Y := z
      let a' : Site D := a
      change ((pattern u f).plan m).pullNode (host f m z' a', a') = (z', a')
      rw [host, pull, back f good])).bijective

/-- Supply delivery: internal if same paths, otherwise new direction. -/
lemma supply (z : Position B Y) (e : Edge D) :
    (pattern u f).supplyAt m (host f m) z e true =
      shift ((pattern u f).plan m).graph false ((pattern u f).supplyAt m (host f m) z e false) := by
  refine Prod.ext ?_ rfl
  change go f (place m e.2) z = (emit m e).elim (go f (place m e.1) z)
    (fun d => ((pattern u f).plan m).graph.send (d, false) (go f (place m e.1) z))
  unfold emit
  split
  · rename_i h; rw [h]; rfl
  · simp only [Option.elim_some, dart, endpt, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
      back f good]

/-- Old cable delivery is internal; tags match by reconstructing slot. -/
lemma old z d :
    (pattern u f).oldAt m (host f m) (f.graph.send (d, false) z) (d, true) =
      shift ((pattern u f).plan m).graph false ((pattern u f).oldAt m (host f m) z (d, false)) := by
  let z' := f.graph.send (d, false) z
  let j := label u (win u f z'.1) here z'.2.2
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · change go f (place m (none, j)) (forget z') = go f (place m (some d, j)) (forget z)
    rw [place_dest, go_cons]
  · change (Sum.inl ((some d, j), (f.graph.send (rev (d, false)) z').2.2) : _ ⊕ Edge D) =
      Sum.inl ((some d, j), z.2.2)
    unfold z'
    rw [good.1]

/-- Recover source: walk back using outgoing site, determined by tag. -/
def decode (x : At (shape D k) (Edge D) B Y) :
    ((B × Y × Vec k) × D) ⊕ (Position B Y × Edge D) :=
  Sum.elim
    (fun (l : Site D × Vec k) =>
      let z := go f (undo (place m l.1)) x.1
      Sum.inl ((z.1.1, z.2, l.2), l.1.1.getD (Classical.arbitrary D)))
    (fun (e : Edge D) => Sum.inr (go f (undo (place m e.1)) x.1, e))
    x.2.2

lemma inject : Function.Injective ((pattern u f).srcBoth m (host f m)) := by
  refine Function.LeftInverse.injective (g := decode f m) ?_
  rintro (⟨z, d⟩ | ⟨z, e⟩)
  · let l := place m (dest u (win u f z.1) z.2.2 d)
    change (let y := go f (undo l) (go f l (forget z)); Sum.inl ((y.1.1, y.2, z.2.2), d)) = _
    rw [back f good]
    rfl
  · let l := place m e.1
    change Sum.inr (go f (undo l) (go f l z), e) = _
    rw [back f good]

lemma valid : (pattern u f).Valid f.graph where
  partition _ _ _ := ⟨fun _ => rfl, fun _ => rfl⟩
  graph := graph_good u f good
  bij := bij u f good
  hosted m := by
    refine ⟨host f m, ?_, old u f good m, supply u f good m, inject u f good m⟩
    rintro ⟨z, a⟩
    let z' : Position B Y := z
    let a' : Site D := a
    change host f m (((pattern u f).plan m).pullNode (z', a')).1 a' = z'
    rw [pull]
    exact forth f good _ _

end

end ShrinkRoutesSec

/-! ## 4. Discount (`Press/Geo/Discount.lean`) -/

section DiscountSec

variable (hLaws : Laws)
include hLaws

/-- Approximate midpoint of near-diameter pair is close to everyone. -/
lemma waist {S : Type} [Fintype S] (p : Price ℚ S) (a b c y : S)
    (bd : ∀ x z, p.d x z ≤ 1) (far : 999 / 1000 ≤ p.d a b)
    (ac : p.d a c ≤ 1 / 2) (bc : p.d b c ≤ 1 / 2) :
    p.d c y ≤ 99 / 100 := by
  have : Nonempty S := ⟨a⟩
  have : Laws := hLaws
  have : Geometry ℚ := geometry (Rat.castHom ℂ)
  obtain ⟨q, eq, mid⟩ := addSite p a b (t := 1 / 2) (by constructor <;> norm_num)
  have same (x z) : q.d (some x) (some z) = p.d x z := by rw [← Price.d_pull, eq]
  have far2 := pow_le_pow_left₀ (by norm_num) far 2
  have short (x : S) := d_mid hLaws q mid (some x)
  simp_rw [same] at short
  have qc : q.d none (some c) ≤ 1 / 20 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    linarith only [short c, far2,
      pow_le_pow_left₀ (d_nn hLaws ..) ac 2, pow_le_pow_left₀ (d_nn hLaws ..) bc 2]
  have qy : q.d none (some y) ≤ 9 / 10 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    linarith only [short y, far2, pow_le_pow_left₀ (d_nn hLaws ..) (bd a y) 2,
      pow_le_pow_left₀ (d_nn hLaws ..) (bd b y) 2]
  rw [← same]
  refine (d_tri hLaws q _ none _).trans ?_
  rw [d_comm hLaws q _ none]
  linarith only [qc, qy]

variable {D : Type} [Fintype D]

/-- Every price within cap provides discounts as needed for `Cost`. -/
theorem discount (p : Price ℚ (Site D))
    (hp : ∀ x y, p.d x y ≤ cap (x, y)) :
    ∃ C : Cost D, C.c = (fun d x y => p.d (none, x) (some d, y)) := by
  let far (d : D) := 999 / 1000 ≤ p.d center (some d, none)
  let w (x : Option D) : ℝ := x.elim 0 (fun d => if far d then 1 / 100 else 0)
  have bd x y : p.d x y ≤ 1 := (hp x y).trans (by unfold cap; split <;> norm_num)
  have cheap m x y (h : place m x = place m y) : p.d x y ≤ 1 / 2 := (hp x y).trans (by
    rw [cap, ite_eq_left ⟨m, h⟩]
    norm_num)
  refine ⟨⟨_, w, fun d x y => ⟨d_nn hLaws .., bd ..⟩, ?_, rfl, ?_, ?_⟩, rfl⟩
  · rintro (_ | d)
    · exact le_rfl
    · simp only [w, Option.elim_some]; split <;> norm_num
  · rintro d (_ | e) y
    · simpa [w] using bd (none, none) (some d, y)
    · simp only [w, Option.elim_some]
      split
      · rename_i h
        -- `(none, some e)` shares a placement path with the center in one mode,
        -- with `(some e, none)` in the other mode; thus an approximate midpoint
        -- when these two are far.
        have := waist hLaws p center (some e, none) (none, some e) (some d, y)
          bd h (cheap false _ _ rfl) (cheap true _ _ rfl)
        linarith
      · rw [add_zero]
        exact bd ..
  · intro d
    unfold rate
    simp only [w, Option.elim_some]
    split
    · linarith [bd (none, none) (some d, none)]
    · rename_i h
      unfold far center at h
      linarith

end DiscountSec

/-! ## 5. ShrinkMove (`Press/Geo/ShrinkMove.lean`) -/

section ShrinkMoveSec

variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Nonempty D] [Fintype B] [Fintype Y] [AddCommGroup Y]

lemma head_shift (u : ℕ) (v : Vec k) (m : Vec k → ℝ) :
    (∑ i ∈ heads k u, m (top u v + i)) = ∑ i ∈ heads k u, m i := by
  have hh i (hi : i ∈ heads k u) : top u v + i ∈ heads k u := by
    rw [mem_heads, top_add, top_top le_rfl, mem_heads.mp hi]
  have inv i (_ : i ∈ heads k u) : top u v + (top u v + i) = i := by
    rw [← add_assoc, vec_sq, zero_add]
  exact sum_nbij' _ _ hh hh inv inv (by intros; rfl)

variable (hLaws : Laws)
include hLaws

lemma quoted (f : Fabric D B (Y × Vec k)) (u : ℕ)
    (uk : u ≤ k) (size : 8 * Fintype.card D ≤ (heads k u).card)
    (z : Box (shape D k) B Y) :
    let p := pattern u f
    Quote (p.layout z.1) (p.ask f z)
      (rate * ow f p z + Fintype.card D * ((heads k u).card : ℝ) * drift f p z) := by
  intro p
  refine ⟨add_nonneg (mul_nonneg rate0 (ow0 ..))
    (mul_nonneg (by positivity) (drift0 ..)), ?_⟩
  intro q hq
  obtain ⟨C, Ceq⟩ := discount hLaws (D := D) q (fun x y => hq (x, y))
  let w := win u f z.1.1
  let forecastAt h := forecast u (w.μ h)
  let motion h := paint (heads k u) (forecastAt h)
  have fn h d : 0 ≤ forecastAt h d := by
    simp only [forecastAt, forecast, w, Stencil.window, Fabric.mean]
    positivity
  have fm h : FairMotion (heads k u) (forecastAt h) (motion h) :=
    painted size (fn h)
  -- Motion labels at neighbors; few movers there too even after pack shifts,
  -- since shifts permute packets.
  let y d r := motion (nextD d) (top u (w.shift here (d, false)) + r)
  have fy d : (∑ i ∈ heads k u, moved (y d i)) ≤ (heads k u).card / 4 :=
    (head_shift u _ (fun r => moved (motion (nextD d) r))).trans_le (fm _).few
  let W d r := ∑ i ∈ packet u r, (f.w (z.1.1, z.2, i) (d, false) : ℝ)
  have err d r (hr : r ∈ heads k u) : |W d r - forecastAt here d| ≤ drift f p z :=
    packet_vol f p z (some (d, false)) u r uk hr
      (by dsimp only [p]; rw [slots_all]; exact mem_univ _)
  -- Incoming is free; outgoing costs given by motion labels, constant per packet.
  have inc i d : q.d ((p.layout z.1).body i) ((p.layout z.1).exit i (d, true)) = 0 :=
    (hLaws.wirelaws (Rat.castHom ℂ) q).self _
  have cost i d : q.d ((p.layout z.1).body i) ((p.layout z.1).exit i (d, false)) =
      C.c d (motion here (top u i)) (y d (top u i)) := by
    change q.d _ (some d, motion (nextD d) (top u (_ + i))) = _
    rw [top_add, Ceq]
    rfl
  -- Sum using packet volumes; conclude by matching estimate.
  rw [← sub_le_iff_le_add']
  refine le_trans (le_of_eq ?_) (match_price C _ _ _ _ (fn _) (fm _) fy W _ err)
  have slots0 : slots p z.1 = univ := slots_all ..
  rw [sum_ask f p z (fun i d => q.d ((p.layout z.1).body i) ((p.layout z.1).exit i d)),
    ow_eq, slots0, mul_comm rate]
  simp only [sum_port, inc, cost, mul_zero, sum_const_zero, add_zero]
  simp only [sum_mul, ← sum_sub_distrib, ← mul_sub]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_packets u]
  refine sum_congr rfl fun r _ => ?_
  unfold W
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_packet.mp hi]

variable (D)

theorem exists_series (cost : Market → ℕ) :
    Nonempty (Series cost 0 D (Edge D)) := by
  -- Use fixed number of packets `2^b`. Thus fixed surcharge.
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (8 * Fintype.card D) (show 1 < 2 by decide)
  let size : ℝ := Fintype.card D * ((2 ^ b : ℕ) : ℝ)
  refine ⟨⟨size, amp (shape D 0) (cost (market D)), amp0, ?_⟩⟩
  filter_upwards [eventually_ge_atTop b] with k hk
  let u := k - b
  have uk : u ≤ k := Nat.sub_le ..
  have heads_card : (heads k u).card = 2 ^ b := by
    apply mul_right_cancel₀ (show 2 ^ u ≠ 0 by positivity)
    rw [card_heads uk, ← pow_add, Nat.add_sub_of_le hk]
  refine ⟨⟨shape D k, stencil u⟩, rfl, ?_⟩
  intro B Y _ _ _ f good
  change Bill f (pattern u f) 0 size
  refine ⟨.inl rfl, by unfold size; positivity, rfl, valid u f good, ?_, ?_,
    fun h => (zero_ne_one h).elim, fun _ _ _ _ _ => rfl, charge u f⟩
  · rw [count]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · intro z _
    have h := quoted hLaws f u uk (heads_card.symm ▸ hb.le) z
    dsimp only at h
    rw [heads_card] at h
    simpa [size] using h

end ShrinkMoveSec

end Conjectures.Bsd.UpperSsFlatsBarrierV3.Press.Geo.Shrink
