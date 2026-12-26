import Conjectures.Bsd.UpperSsFlatsBarrierV3.G01BillEnergyRates
import Conjectures.Bsd.UpperSsFlatsBarrierV3.G02MotionShrinkDiscount
import Conjectures.Bsd.UpperSsFlatsBarrierV3.G03aProbeDiffuseBundle

/-!
`Press/Geo` Track G03b: `Refresh`, `RefreshRoutes`, `RefreshMove`, `Strategy`.
Provides `Geo.technique [Laws] (hmesh : EucMeshAPI) : Technique`.
Verbatim port of
`OAI/NumberTheory/HeckeWeil/Flats/Press/Geo/{Refresh,RefreshRoutes,RefreshMove,Strategy}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3.Press.Geo

open scoped Classical BigOperators
open Finset Filter
open Conjectures.Bsd.UpperSsFlatsBarrierV3.Press
open Conjectures.Bsd.UpperFlatsV1
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Refresh

/-! ## 1. Refresh (`Press/Geo/Refresh.lean`) -/

section RefreshSec

variable (a : Batch)

/-- Copies of connector direction (only first used); and mesh directions. -/
abbrev Dir := Fin 6 ⊕ Fin a.d

abbrev Edge := Fin a.d × Fin a.M

def ends (e : Edge a) (t : Bool) := if t then a.mesh.step e.1 e.2 else e.2

def market : Market where
  S := alphabet (Fin a.M)
  A := alphabet (Edge a)
  endpt := ends a
  cost _ := 1
  pos _ := zero_lt_one
  size := (Fintype.card_fin _).symm ▸ a.large
  connected x _ h step := a.mesh.walk x h (fun i y => step (i, y))
  ε := epsilon
  εpos := epsPos

/-- Location within base/remaining lane: subpack head and mesh port. -/
abbrev Site (k : ℕ) := Vec k × Fin a.M

/-- One cell per box-site pair (market sites are the mesh ports). -/
def shape (D : Type) [Fintype D] (k : ℕ) : Shape where
  market := market a
  R := alphabet (Vec k)
  L := alphabet (Site a k)
  C := alphabet Unit
  T := alphabet ((D × Vec k) ⊕ Edge a)

variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]

/-- This exit pin is assigned here. -/
def wired (s : Sizes D) (x : Site a k) (pin : Port D × Vec k) : Prop :=
  spot a s (some pin.1) pin.2 = x

/--
Connector via arbitrary representative: if assigned a bundle for
a signed exit, follow it to counterpart at neighbor. Else self-link.
-/
def link (S : Role D → Sizes D) (off : Port D → Vec k)
    (x : Site a k) : Role D × Site a k :=
  if h : ∃ pin, wired a (S none) x pin then
    let p := h.choose
    (some p.1, spot a (S (some p.1)) (some (rev p.1)) (off p.1 + p.2))
  else (none, x)

/-- New direction step: specify walk and target location there. -/
def step (S : Role D → Sizes D) (off : Port D → Vec k)
    (x : Site a k) : Dir a → Role D × Site a k
  | .inl _ => link a S off x
  | .inr j => (none, x.1, a.mesh.step j x.2)

def layout (s : Sizes D) (l : Vec k) : Layout (shape a D k) k D where
  active i := decide (l = top s.t i)
  body i := (spot a s none i).2
  exit i d := (spot a s (some d) i).2

/--
Old cables use connector; supplies use mesh. Tags remember
original direction and outgoing slot, or supply edge.
-/
def route (off : Port D → Vec k) : Routes (shape a D k) k D (Dir a) where
  old i d := (some (.inl 0), Sum.inl (d.1, if d.2 then off d + i else i))
  supply e := (some (.inr e.1), Sum.inr e)

def request (r : Role D) : H D (k + 2) := (r, here (k + 1))

def build (S : Role D → Sizes D) (off : Port D → Vec k) :
    Local (shape a D k) k D (Dir a) (H D (k + 2)) where
  layout := layout a (S none)
  owner := top (S none).t
  dart _ x d :=
    let dest := step a S off x d.1
    (request dest.1, dest.2)
  pull _ x _ := (request none, x)
  routes _ _ := route a off

/-- See enough to compute schedules here and at neighbors. -/
def stencil : Stencil (shape a D k) k D (Dir a) where
  H := H D (k + 2)
  path := path
  rule w := build a (fun r => localSizes a (child w r)) (w.shift (here (k + 2)))

variable (f : Fabric D B (Y × Vec k))

def off b (d : Port D) := (f.graph.dart b d).2.2

def near b r := schedule a f (nb f b r)

/-- Pattern expressed via actual schedules. -/
def pattern := (stencil a).assemble ((stencil a).loc f.graph)
  (fun b => build a (near a f b) (off f b))

lemma real_pattern : (stencil a).pattern f = pattern a f := by
  unfold Stencil.pattern pattern
  congr 1
  funext b
  change build a (fun r => localSizes a (child (win f _ b) r))
    ((win f _ b).shift (here (k + 2))) = _
  simp only [child_win, local_win]
  simp only [win, path_here]
  rfl

lemma slots_eq b (l : Vec k) :
    slots (pattern a f) (b, l) = packet (span f b) l := by
  ext i
  simp only [slots, mem_filter, mem_univ, true_and, mem_packet]
  change decide (l = top (span f b) i) = true ↔ _
  simp [eq_comm]

def offset (b : B) (r : Role D) : Y :=
  r.elim 0 (fun p => (f.graph.dart b p).2.1)

omit [Fintype B] [Fintype Y] in
lemma loc b r : (stencil a).loc f.graph b (request r) = (nb f b r, offset f b r) := by
  unfold Stencil.loc
  have h : (stencil (D := D) (k := k) a).path (request r) = r.toList := by
    change _ ++ path (here (k + 1)) = _
    rw [path_here, List.append_nil]
  rw [h]
  cases r
  · rfl
  · simp [Frame.walk, Frame.send, nb, offset]

lemma active_iff b (l : Vec k) i :
    ((pattern a f).layout (b, l)).active i ↔ l = (pattern a f).owner b i :=
  decide_eq_true_iff

lemma pull m b (x : Site a k) y :
    ((pattern a f).plan m).pullNode (((b, x), y), ()) = (((b, x.1), y), x.2) := by
  let z := (stencil a).loc f.graph b (request none)
  change (((z.1, x.1), z.2 + y), x.2) = _
  unfold z
  rw [loc]
  change (((b, x.1), (0 : Y) + y), x.2) = _
  rw [zero_add]

def direction b := step a (near a f b) (off f b)

lemma sent m j t b (x : Site a k) y :
    ((pattern a f).plan m).graph.send (j, t) ((b, x), y) =
      let dest := direction a f b x j
      ((nb f b dest.1, dest.2), offset f b dest.1 + y) := by
  let d := direction a f b x j
  let z := (stencil a).loc f.graph b (request d.1)
  change ((z.1, d.2), z.2 + y) = ((nb f b d.1, d.2), offset f b d.1 + y)
  unfold z
  rw [loc]

lemma send_mesh m j t b (x : Site a k) y :
    ((pattern a f).plan m).graph.send (.inr j, t) ((b, x), y) =
      ((b, x.1, a.mesh.step j x.2), y) := by
  rw [sent]
  simp [direction, step, nb, offset]
  rfl

end RefreshSec

/-! ## 2. RefreshRoutes (`Press/Geo/RefreshRoutes.lean`) -/

section RefreshRoutesSec

variable (a : Batch)
variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]
variable (f : Fabric D B (Y × Vec k)) (good : f.Good) (room : Room a D)

def slot b p (i : Vec k) := spot a (schedule a f b) (some p) i

def target b (pin : Port D × Vec k) :=
  (some pin.1, slot a f (nb f b (some pin.1)) (rev pin.1) (off f b pin.1 + pin.2))

section
include good room

/-- Bundle match across cable: sizes agree, and translation maps packets to packets. -/
lemma same_bundle b p q i j (h : slot a f b p i = slot a f b q j) :
    target a f b (p, i) = target a f b (q, j) := by
  obtain ⟨heq, hj⟩ := (spot_eq a (schedule_ok a f room b) _ _ _ _).mp h
  obtain rfl : p = q := Option.some.inj heq
  refine Prod.ext rfl ((spot_eq a (schedule_ok a f room _) _ _ _ _).mpr ⟨rfl, ?_⟩)
  change top ((schedule a f _).u (back (some p))) (off f b p + i) =
    top ((schedule a f _).u (back (some p))) (off f b p + j)
  rw [u_back a f good, top_add, top_add, hj]

lemma slot_direction b p i j :
    direction a f b (slot a f b p i) (.inl j) = target a f b (p, i) := by
  have h : ∃ pin, wired a (near a f b none) (slot a f b p i) pin := ⟨(p, i), rfl⟩
  rw [direction, step, link, dite_eq_left h]
  exact same_bundle a f good room b h.choose.1 p h.choose.2 i h.choose_spec

end

/-- Cell for exit. -/
def atSlot (z : B × Y × Vec k) (p : Port D) : Cell (shape a D k) B Y :=
  ((z.1, slot a f z.1 p z.2.2), z.2.1)

section
include good room

/-- Connector sends cell to partner cell. -/
lemma goes z p j t m :
    ((pattern a f).plan m).graph.send (.inl j, t) (atSlot a f z p) =
      atSlot a f (f.graph.send p z) (rev p) := by
  rw [atSlot, sent, slot_direction a f good room]
  rfl

private lemma graph_good_aux m (j : Dir a) (t : Bool) (b : B) (x : Site a k) (y : Y) :
    ((pattern a f).plan m).graph.send (rev (j, t))
      (((pattern a f).plan m).graph.send (j, t) ((b, x), y)) = ((b, x), y) := by
  cases j with
  | inl j =>
    rw [rev]
    by_cases h : ∃ pin, wired a (near a f b none) x pin
    · obtain ⟨⟨p, i⟩, hx⟩ := h
      change slot a f b p i = x at hx
      subst x
      change ((pattern a f).plan m).graph.send _
        (((pattern a f).plan m).graph.send _ (atSlot a f (b, y, i) p)) =
        atSlot a f (b, y, i) p
      rw [goes a f good room, goes a f good room, good.1, rev_rev]
    · have fixed (t' : Bool) :
          ((pattern a f).plan m).graph.send (.inl j, t') ((b, x), y) = ((b, x), y) := by
        rw [sent, direction, step, link, dite_eq_right h]
        simp [nb, offset]
        rfl
      exact (congrArg (((pattern a f).plan m).graph.send (.inl j, !t)) (fixed t)).trans (fixed (!t))
  | inr j =>
    have h1 := send_mesh a f m j t b x y
    have h2 := send_mesh a f m j (!t) b (x.1, a.mesh.step j x.2) y
    have h3 : ((b, x.1, a.mesh.step j (a.mesh.step j x.2)), y) = ((b, x), y) :=
      congrArg (fun s => ((b, x.1, s), y)) (a.mesh.back j x.2)
    exact (congrArg (((pattern a f).plan m).graph.send (.inr j, !t)) h1).trans (h2.trans h3)

lemma graph_good m : ((pattern a f).plan m).graph.Good := by
  rintro ⟨j, t⟩ ⟨⟨b, x⟩, y⟩
  exact graph_good_aux a f good room m j t b x y

end

def host (z : Box (shape a D k) B Y) (s : Fin a.M) : Cell (shape a D k) B Y :=
  ((z.1.1, z.1.2, s), z.2)

lemma bij m : Function.Bijective ((pattern a f).plan m).pullNode := by
  exact (Equiv.mk ((pattern a f).plan m).pullNode
    (fun z => (host a z.1 z.2, ()))
    (by
      rintro ⟨⟨⟨b, x⟩, y⟩, ⟨⟩⟩
      let x' : Site a k := x
      change (host a (((pattern a f).plan m).pullNode (((b, x'), y), ())).1
        (((pattern a f).plan m).pullNode (((b, x'), y), ())).2, ()) = (((b, x'), y), ())
      rw [pull]; rfl)
    (by
      rintro ⟨⟨⟨b, l⟩, y⟩, s⟩
      let l' : Vec k := l
      let s' : Fin a.M := s
      change ((pattern a f).plan m).pullNode (host a ((b, l'), y) s', ()) = (((b, l'), y), s')
      simp only [host, pull]; rfl)).bijective

/-- Source decoding by tag. -/
def decode (x : At (shape a D k) (Dir a) B Y) :
    ((B × Y × Vec k) × D) ⊕ (Box (shape a D k) B Y × Edge a) :=
  Sum.elim
    (fun t => Sum.inl ((x.1.1.1, x.1.2, t.2), t.1))
    (fun e => Sum.inr (((x.1.1.1, x.1.1.2.1), x.1.2), e))
    x.2.2

lemma inject m : Function.Injective ((pattern a f).srcBoth m (host a)) :=
  Function.LeftInverse.injective (g := decode a) (by rintro (_ | _) <;> rfl)

include good room in
lemma valid : (pattern a f).Valid f.graph where
  partition := active_iff a f
  graph := graph_good a f good room
  bij := bij a f
  hosted m := by
    refine ⟨host a, ?_, ?_, ?_, inject a f m⟩
    · rintro ⟨⟨⟨b, x⟩, y⟩, ⟨⟩⟩
      let x' : Site a k := x
      change host a (((pattern a f).plan m).pullNode (((b, x'), y), ())).1
        (((pattern a f).plan m).pullNode (((b, x'), y), ())).2 = ((b, x'), y)
      rw [pull]
      rfl
    · intro z d
      refine Prod.ext (goes a f good room z (d, false) 0 false m).symm
        (Prod.ext rfl ?_)
      let z' := f.graph.send (d, false) z
      change (Sum.inl (d, (f.graph.send (rev (d, false)) z').2.2) : _ ⊕ Edge a)
        = Sum.inl (d, z.2.2)
      unfold z'
      rw [good.1]
    · intro z e
      exact Prod.ext (send_mesh a f m e.1 false z.1.1 (z.1.2, e.2) z.2).symm rfl

end RefreshRoutesSec

/-! ## 3. RefreshMove (`Press/Geo/RefreshMove.lean`) -/

section RefreshMoveSec

variable (a : Batch)
variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]
variable (f : Fabric D B (Y × Vec k)) (good : f.Good) (room : Room a D)

lemma busy b (l : Vec k) : Busy f (pattern a f) (b, l) ↔
    f.live b ∧ l ∈ heads k (span f b) := by
  rw [Busy, slots_eq]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨i, hi⟩
    rw [← mem_packet.mp hi]
    exact top_mem
  · intro h
    exact ⟨l, mem_packet.mpr (mem_heads.mp h)⟩

include good in
lemma count : N f (pattern a f) * 2 ^ k ≤ 8 * (f.n : ℝ) := by
  have hN : N f (pattern a f) =
      ∑ y : Y, ∑ b : B, ∑ l : Vec k,
        if f.live b ∧ l ∈ heads k (span f b) then (1 : ℝ) else 0 := by
    change (∑ z : (B × Vec k) × Y, if Busy f (pattern a f) z.1 then (1 : ℝ) else 0) = _
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => sum_congr rfl fun l _ => ?_
    exact if_congr (busy a f b l) rfl rfl
  rw [hN]
  simp only [ite_and, ← ite_sum_zero, sum_boole,
    ← sum_filter, sum_const, card_univ, nsmul_eq_mul]
  calc
    _ ≤ Fintype.card Y * (8 * ((active f).card : ℝ)) * 2 ^ k := by
      gcongr 2
      refine le_trans ?_ (span_count f good)
      exact sum_le_sum (fun _ _ => Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2)))
    _ = _ := by simp [Fabric.n, active]; ring

variable (b : B) (l : Vec k) (y : Y)

/--
Drift plus relative-volume budget times level suffices.
Singleton could be over budget in forecast but drift covers actuals.
-/
lemma paid (r) {u : ℕ} (uk : u ≤ k) (j : Vec k) (hj : j ∈ heads k u)
    (hs : top (span f b) j = l)
    (Dollars : ℝ) (pos : 0 ≤ Dollars) (bud : u ≠ 0 → 2 ^ u * rel f b r ≤ Dollars) :
    ∑ i ∈ packet u j, (f.vol (b, y, i) r : ℝ) ≤ Dollars * f.level + drift f (pattern a f) ((b, l), y) := by
  have active : j ∈ slots (pattern a f) (b, l) := by rwa [slots_eq, mem_packet]
  by_cases h : u = 0
  · rw [h, packet_zero, sum_singleton]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine (Nat.cast_le.mpr ?_).trans (drift_load f (pattern a f) ((b, l), y) active)
    cases r
    · exact le_rfl
    · exact f.load_one _ _
  · have hi := bud h
    rw [rel, ← mul_div_assoc, div_le_iff₀ (level_pos f)] at hi
    exact (sub_le_iff_le_add'.mp (le_of_abs_le (packet_vol f (pattern a f) ((b, l), y) r u j uk hj active))).trans
      (add_le_add_left hi _)

lemma cap (hl : l ∈ heads k (span f b)) :
    wt f (pattern a f) ((b, l), y) ≤ xscale f + drift f (pattern a f) ((b, l), y) := by
  rw [wt_eq]
  simp only [slots_eq]
  exact paid a f b l y none (span_le f b) l hl (mem_heads.mp hl) _ (by positivity)
    (span_low f)

/-- Volume allowance per mesh port. -/
def amount (z' : Box (shape a D k) B Y) :=
  (16 * 2 ^ k / a.M) * f.level + drift f (pattern a f) z'

lemma amount0 : 0 ≤ amount a f ((b, l), y) := by
  exact add_nonneg (by positivity) (drift0 ..)

section
variable (ψ : Fin a.M → ℝ) (hn : ∀ x, 0 ≤ ψ x)
include hn

/-- Charge role volumes by mesh-port tariffs. -/
lemma role_bill r :
    ∑ i ∈ packet (span f b) l, (f.vol (b, y, i) r : ℝ) * ψ (spot a (schedule a f b) r i).2 ≤
    amount a f ((b, l), y) *
      ∑ j ∈ (schedule a f b).slotsOf l r, ψ (encoder a (schedule a f b) l ⟨r, j⟩) := by
  rw [← partition (ub a f b r), mul_sum]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hj, hs⟩ := mem_filter.mp hj
  have h := paid a f b l y r ((ub a f b r).trans (span_le ..)) j hj hs
    (16 * 2 ^ k / a.M) (by positivity) (u_low a f)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (hn _))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have eq := mem_packet.mp hi
  have ht : top (schedule a f b).t i = l := by
    change top (span f b) _ = _; rw [← top_top (ub a f b r), eq]; exact hs
  simp [spot, ht, eq]

include room in
/-- Thus pays at most allowance × full mesh-port tariff sum. -/
lemma hub (hl : l ∈ heads k (span f b)) :
    (∑ i ∈ packet (span f b) l, ∑ r, (f.vol (b, y, i) r : ℝ) * ψ (spot a (schedule a f b) r i).2) ≤
      amount a f ((b, l), y) * ∑ x, ψ x := by
  rw [sum_comm]
  refine (sum_le_sum (fun r _ => role_bill a f b l y ψ hn r)).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (amount0 ..)
  calc
    _ = ∑ t ∈ (schedule a f b).reservations l, ψ (encoder a (schedule a f b) l t) := by
      rw [Sizes.reservations, sum_sigma']
    _ ≤ _ := by
      rw [← sum_image (enc_inj a ((schedule_ok a f room b).small hl))]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hn x)

end

variable (hLaws : Laws)
include hLaws

include room in
/--
Use mesh center for given price; tariffs = distances to center.
Sum at most `3 M`; covers price by triangle (one role per end of demand).
-/
lemma quoted (hl : l ∈ heads k (span f b)) :
    Quote ((pattern a f).layout (b, l)) ((pattern a f).ask f ((b, l), y))
      (rate * ow f (pattern a f) ((b, l), y) +
        (3 * a.M) * drift f (pattern a f) ((b, l), y) + 100 * 1 * xscale f) := by
  have ow := mul_nonneg rate0 (ow0 f (pattern a f) ((b, l), y))
  have := drift0 f (pattern a f) ((b, l), y)
  have := xscale0 f
  refine ⟨by positivity, ?_⟩
  intro (p : Price ℚ (Fin a.M)) hp
  obtain ⟨c, hc⟩ := a.mesh.center p (fun j x => by
    have : p.d x (a.mesh.step j x) ≤ ((1 : ℚ) : ℝ) := hp (j, x)
    simpa using this)
  have mp : 0 < (a.M : ℝ) := by exact_mod_cast (by have := a.large; omega : 0 < a.M)
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin, div_le_iff₀ mp] at hc
  have bound : amount a f ((b, l), y) * (∑ x, p.d c x) ≤ _ :=
    mul_le_mul_of_nonneg_left hc (amount0 ..)
  have endpt : amount a f ((b, l), y) * (3 * a.M) =
      (3 * a.M) * drift f (pattern a f) ((b, l), y) + 48 * xscale f := by
    unfold amount xscale
    field_simp
    ring
  erw [sum_ask f (pattern a f) ((b, l), y)
    (fun i d => p.d (((pattern a f).layout (b, l)).body i)
      (((pattern a f).layout (b, l)).exit i d))]
  simp only [slots_eq]
  refine le_trans ?_
    ((hub a f room b l y (p.d c) (p.d_nonneg c) hl).trans (bound.trans ?_))
  · have law := hLaws.wirelaws (Rat.castHom ℂ) p
    refine sum_le_sum fun i _ => ?_
    rw [Fintype.sum_option]
    simp only [Fabric.vol, Fabric.load, Nat.cast_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun d _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [law.comm c]
    exact law.triangle _ c _
  · rw [endpt]
    exact add_le_add (le_add_of_nonneg_left ow)
      (mul_le_mul_of_nonneg_right (by norm_num) (xscale0 f))

include good room in
lemma billing : Bill f (pattern a f) 1 (3 * a.M) where
  casesR := .inr rfl
  g0 := by positivity
  market := rfl
  valid := valid a f good room
  count := count a f good
  quoted := by
    rintro ⟨⟨bb, ll⟩, yy⟩ h
    exact quoted a f room bb ll yy hLaws ((busy ..).mp h).2
  cap := by
    rintro _ ⟨⟨bb, ll⟩, yy⟩ h
    exact cap a f bb ll yy ((busy ..).mp h).2
  old h := (one_ne_zero h).elim
  cost _ _ := by
    change 1 + 1 ≤ 2 * ((1 : ℚ) : ℝ)
    norm_num

variable (D)

/-- Series with amplification and surcharge independent of `k`. -/
theorem exists_series (room : Room a D) (cost : Market → ℕ) :
    Nonempty (Series cost 1 D (Dir a)) := by
  refine ⟨⟨3 * a.M, amp (shape a D 0) (cost (market a)), amp0, Eventually.of_forall fun k => ?_⟩⟩
  refine ⟨⟨shape a D k, stencil a⟩, rfl, ?_⟩
  intro B Y _ _ _ f good
  change Bill f ((stencil a).pattern f) _ _
  rw [real_pattern]
  exact billing a f good room hLaws

end RefreshMoveSec

end Refresh

/-! ## 4. Strategy (`Press/Geo/Strategy.lean`) -/

section StrategySec

open Refresh (Batch)

/-- Directions after refresh and `i` shrink steps. -/
def dirs (a : Batch) : ℕ → Alphabet
  | 0 => alphabet (Refresh.Dir a)
  | n + 1 => alphabet (Shrink.Edge (dirs a n))

variable (a : Batch)

lemma starts : 6 ≤ Fintype.card (dirs a 0).ty := by
  change 6 ≤ Fintype.card (Fin 6 ⊕ Fin a.d)
  simp

lemma nonempty_dir (i : ℕ) : Nonempty (dirs a i) := by
  cases i with
  | zero => exact ⟨Sum.inl 0⟩
  | succ i => exact ⟨((none, none), (none, none))⟩

def size (i : ℕ) := 16 * (Fintype.card (dirs a i).ty + 1)

lemma growth i : size a (i + 1) ≤ (size a i) ^ 4 := by
  let d := Fintype.card (dirs a i).ty
  have hd : Fintype.card (dirs a (i + 1)).ty = (d + 1) ^ 4 := by
    change Fintype.card (Shrink.Edge (dirs a i)) = _
    simp only [Fintype.card_prod, Fintype.card_option, d]
    ring
  unfold size
  rw [hd]
  change 16 * ((d + 1) ^ 4 + 1) ≤ (16 * (d + 1)) ^ 4
  rw [mul_pow]
  have : 0 < (d + 1) ^ 4 := by positivity
  omega

lemma size_le i : size a i ≤ (max 2 a.d) ^ (10 * 4 ^ i) := by
  induction i with
  | zero =>
    change 16 * (Fintype.card (Fin 6 ⊕ Fin a.d) + 1) ≤ _
    simp only [Fintype.card_sum, Fintype.card_fin, pow_zero, mul_one]
    calc
      _ ≤ (max 2 a.d) * (2 ^ 9) := by omega
      _ ≤ (max 2 a.d) * (max 2 a.d) ^ 9 := by gcongr; exact le_max_left ..
      _ = _ := (pow_succ' ..).symm
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, pow_mul (max ..) (_ * _) 4]
    exact (growth ..).trans (Nat.pow_le_pow_left ih _)

/--
Given length `i`, can close back up with ample room for refresh:
number of mesh ports can beat any fixed power of the degree.
-/
lemma batch_exists (hmesh : EucMeshAPI) {n : ℕ} (npos : 0 < n) (fail : ¬ EucFlatOAI n) (i : ℕ) :
    ∃ a : Batch, Refresh.Room a (dirs a i) := by
  let r := (10 * 4 ^ i) * 2
  have rp : 0 < r := by unfold r; positivity
  obtain ⟨e, re, d, de, ⟨mesh⟩⟩ := hmesh n npos fail r rp r
  let a : Batch := ⟨2 ^ e, d, (Nat.le_self_pow (by omega) _), mesh⟩
  have big : size a i ^ 2 ≤ a.M := by
    refine (Nat.pow_le_pow_left (size_le a i) 2).trans ?_
    rw [← pow_mul]
    change (max 2 d) ^ r ≤ 2 ^ e
    rcases max_choice 2 d with h | h
    · rw [h]; gcongr
    · rw [h]; exact de
  refine ⟨a, ?_⟩
  unfold Refresh.Room Refresh.g
  norm_cast
  refine le_trans ?_ big
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, size]
  rw [show 16 = (4 : ℕ) ^ 2 by decide, ← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

def rise : ℝ := 1000001 / 1000000

lemma rise_gt : 1 < rise := by unfold rise; norm_num

variable {a} {cost : Market → ℕ} {last : ℕ}
  (shrink : ∀ i, Series cost 0 (dirs a i) (dirs a (i + 1)))
  (refresh : Series cost 1 (dirs a last) (dirs a 0))

/-- Weight on V: drops rapidly during shrink to cover amplification. -/
def coeff : ℕ → ℝ
  | 0 => 1 / (refresh.amp + 1)
  | i + 1 => coeff i / ((shrink i).amp * 3 + 1)

lemma coeff_pos (i) : 0 < coeff shrink refresh i := by
  induction i with
  | zero => rw [coeff]; have := refresh.amp0; positivity
  | succ i _ => rw [coeff]; have := (shrink i).amp0; positivity

/-- Weight on W rises exponentially. -/
def weight (i : ℕ) : Weight where
  a := rise ^ i
  b := coeff shrink refresh i
  a_ge := one_le_pow₀ rise_gt.le
  b_nn := (coeff_pos ..).le

/--
Many shrinks then one refresh. Enough rise before refresh to pay
for refresh even charging 4× (thus ratio 1/4).
-/
lemma step (high : 10000 ≤ rise ^ last) (i : Fin (last + 1)) :
    ∀ᶠ k in atTop, ∃ m : Move k (dirs a i) (dirs a (nextPhase i)),
      Sound cost (weight shrink refresh i) (weight shrink refresh (nextPhase i)) (ratio i) m := by
  unfold ratio nextPhase
  by_cases h : i.val = last
  · rw [ite_eq_left h, dite_eq_left h, h, Fin.val_zero]
    apply refresh.eventually_sound
    · have ha : coeff shrink refresh 0 * refresh.amp ≤ 1 := by
        rw [coeff, div_mul_eq_mul_div, div_le_one]
        · linarith
        · linarith [refresh.amp0]
      simp only [wRate, weight, pow_zero, rate, eps, epsilon]
      push_cast
      linarith only [high, ha]
    · simp only [weight]
      linarith only [coeff_pos shrink refresh last]
  · rw [ite_eq_right h, dite_eq_right h]
    apply (shrink i).eventually_sound
    · have p : 0 < rise ^ i.val := pow_pos (zero_lt_one.trans rise_gt) _
      simp only [wRate, weight, pow_succ, rate, eps, epsilon]
      push_cast
      unfold rise at p ⊢
      linarith only [p]
    · simp only [weight, coeff]
      have := (shrink i).amp0
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith only [coeff_pos shrink refresh i]

/-- Main Geo track export: geometric contraction strategy from `Laws` and `EucMeshAPI`. -/
theorem technique (hLaws : Laws) (hmesh : EucMeshAPI) : Technique where
  exists_strategy npos fail cost := by
    -- Order: length, mesh, series with fixed amplification,
    -- then phase weights, finally pack size.
    obtain ⟨last, high⟩ := pow_unbounded_of_one_lt 10000 rise_gt
    obtain ⟨a, room⟩ := batch_exists hmesh npos fail last
    have shr (i) : Nonempty (Series cost 0 (dirs a i) (dirs a (i + 1))) := by
      have := nonempty_dir a i
      exact Shrink.exists_series (dirs a i) hLaws cost
    let shrink i := Classical.choice (shr i)
    obtain ⟨refresh⟩ : Nonempty (Series cost 1 (dirs a last) (dirs a 0)) :=
      Refresh.exists_series a (dirs a last) hLaws room cost
    obtain ⟨k, h⟩ := (eventually_all.mpr (step shrink refresh high.le)).exists
    choose move sound using h
    exact ⟨⟨k, last, fun i => dirs a i, starts a, fun i => weight shrink refresh i, move, sound⟩⟩

end StrategySec

end Conjectures.Bsd.UpperSsFlatsBarrierV3.Press.Geo
