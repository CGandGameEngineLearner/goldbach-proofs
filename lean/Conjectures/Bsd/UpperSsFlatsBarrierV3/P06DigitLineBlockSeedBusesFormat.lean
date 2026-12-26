import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Balance
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P01LaneNetPatternTechnique
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P03WalshPageTilePackScore
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P04CellExchangeRoutesTransfer
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P05SaleOffer

/-!
`Press` Wave 3: `Digit`, `Line`, `Auction`, `Block`, `Buses`, `Seed`, `Format`.
Verbatim port with Apache-2.0 attribution from `openai/math` at commit
`25d68c071b4859f800ddbe07a3d51f37830104d2`:
`OAI/NumberTheory/HeckeWeil/Flats/Press/{Digit,Line,Auction,Block,Buses,Seed,Format}.lean`.
-/

noncomputable section

open Finset
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.PatchUpperFaithfulV3.V3

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3.Press

/-! ## 1. Digit (`Press/Digit.lean`) -/

section DigitSec

open scoped Classical

variable {g : Shape} {k : ℕ} {D D' B Y J : Type}

lemma digits_exist (n : ℕ) (z : ℤ) :
    ∃ f : Fin n → ℤ, (∀ i, |f i| ≤ 1) ∧
      (|z| < 2 ^ n → z = ∑ i, 2 ^ i.val * f i) := by
  induction n generalizing z with
  | zero =>
    refine ⟨fun _ => 0, by simp, ?_⟩
    simp
  | succ n ih =>
    let h := if z < 0 then (z + 1) / 2 else z / 2
    obtain ⟨f, hf, eq⟩ := ih h
    refine ⟨Fin.cons (z - 2 * h) f, ?_, fun hz => ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero, abs_le]; unfold h; split <;> omega
      | succ i => rw [Fin.cons_succ]; exact hf _
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_mul,
      Fin.val_succ, pow_succ', mul_assoc, ← mul_sum]
    rw [← eq]
    · ring
    rw [pow_succ, abs_lt] at hz; rw [abs_lt]
    unfold h; split <;> omega

variable {n : ℕ}

/-- Take digit plane `i` through the gate. -/
def Gate.digit (g : Gate D J) (i : Fin n) : Gate D J where
  w := g.w
  sign e x := (digits_exist _ (g.sign e x)).choose i

/-- Take a digit plane per gate. -/
def Row.digit (r : Row D B Y J) (i : B × Y → Fin n) : Row D B Y J where
  graph := r.graph
  gate z := (r.gate z).digit (i z)

lemma Row.digit_small (r : Row D B Y J) (i : B × Y → Fin n) : (r.digit i).Small :=
  fun z e x => (digits_exist n ((r.gate z).sign e x)).choose_spec.1 _

variable [Fintype D] [Fintype B] [Fintype Y] [Fintype D'] [AddCommGroup Y]

/-- Expand by digit assignment, yielding ternary rows. -/
lemma Row.digits (r : Row D B Y J) (h : ∀ z e x, |(r.gate z).sign e x| < 2 ^ n) (e) :
    r.eval e = ∑ i ∈ grid (fun _ : B × Y => (univ : Finset (Fin n))),
      2 ^ (∑ z, (i z).val) * (r.digit i).eval e := by
  let sign (x) z (d : Fin n) :=
    ((r.gate z).digit d).sign (e z) (r.graph.feed x z)
  calc
    _ = ∑ x ∈ r.input, ∏ z, ∑ d : Fin n, 2 ^ d.val * sign x z d := by
      refine sum_congr rfl fun x _ => prod_congr rfl fun z _ =>
        (digits_exist n _).choose_spec.2 (h z _ _)
    _ = _ := by
      simp_rw [prod_sum_grid, prod_mul_distrib, prod_pow_eq_pow_sum]
      rw [sum_comm]; simp_rw [← mul_sum]; rfl

namespace Exchange

variable (x : Exchange g k D D' B Y J)

/-- Digit expansion after regrouping. -/
lemma next (ok : x.OK) (h : ∀ z, (x.batch z).pile * 2 < n) (e) :
    x.row.contract x.sheet e =
      ∑ i ∈ grid (fun _ : Cell g B Y => (univ : Finset (Fin n))),
        2 ^ (∑ z, (i z).val) * (x.raw.digit i).eval (x.nextExt e) := by
  rw [← x.exchange e ok]
  have hx := x.raw.digits (n := n) (fun z e y =>
    ((x.batch z).gate_bound (fun c => ok (x.plan.pullNode (z, c)).1) e y).trans_lt
      (pow_lt_pow_right₀ (by decide) (by simpa [mul_two] using h z))) (x.nextExt e)
  exact hx

end Exchange

end DigitSec

/-! ## 2. Line (`Press/Line.lean`) -/

section LineSec

variable {g : Shape} {D D' B J A : Type} {k n h l : ℕ}

/-- One line of exterior input (or none), aligned along whole low stripe. -/
abbrev Line (A : Type) (l : ℕ) := Option (A × Vec l)

/-- Assignment of lines. -/
abbrev Lines (A B J : Type) (n l : ℕ) := B → Vec n → J → Line A l

namespace Lines

variable (s : Lines A B J n l)

/-- Chunk-letter address as seen at socket. -/
def spot (z : (B × Lane n l) × J) : Option (A × Vec l) :=
  (s z.1.1 z.1.2.1 z.2).map fun p => (p.1, p.2 + z.1.2.2)

/-- No letter used more than once; implies no chunk assigned on multiple lines. -/
def Thin : Prop :=
  ∀ z z' p, s.spot z = some p → s.spot z' = some p → z = z'

lemma Thin.base {s : Lines A B J n l} (h : s.Thin) {b b' x x' j j' a t t'}
    (h₁ : s b x j = some (a, t)) (h₂ : s b' x' j' = some (a, t')) :
    (b, x, j) = (b', x', j') :=
  congrArg (fun p => (p.1.1, p.1.2.1, p.2)) (h ((b, x, -t), j) ((b', x', -t'), j') (a, 0)
    (by simp [spot, h₁]) (by simp [spot, h₂]))

/-- Socket data from exterior. -/
def ext (e : A → Vec l → ℕ) (z : B × Lane n l) (j : J) : ℕ :=
  (s.spot (z, j)).elim 0 fun p => e p.1 p.2

end Lines

namespace Pattern

open scoped Classical

variable (p : Pattern g k D D' B (Lane h l)) (m : Bool) (σ : Mix n h k l)
  (s : Lines A B J n l)

/-- New socket address: take old address at body; absent on padding. -/
def nextSpot (z : Cell g B (Lane h l)) (j : More g k J) : Line A l :=
  let t := (p.plan m).pullNode (z, j.1)
  let a := p.layout t.1.1
  if a.active j.2.1 ∧ a.body j.2.1 = t.2 then
    s.spot (sendPos σ.get (coord t.1 j.2.1), j.2.2)
  else none

/-- Routing lines after assembly of the next row: sample new addresses at low lane zero. -/
def nextLines : Lines A (CellBase g B) (More g k J) h l :=
  fun b x => p.nextSpot m σ s (b, x, 0)

/-- Addresses transported along stripe, since the mixer fixes low translations. -/
lemma spot_next (u) : (p.nextLines m σ s).spot u = p.nextSpot m σ s u.1 u.2 := by
  rcases u with ⟨⟨b, x, y⟩, j⟩
  have stripe (w : Lane h l) (i : Vec k) :
      σ.get (w + (x, y), i) = σ.get (w + (x, 0), i) + (0, y) := by
    rw [← σ.stripe y, ← map_add]; simp [add_assoc]
  simp only [Lines.spot, nextLines, nextSpot, Plan.pullNode, sendPos, coord,
    Equiv.prodCongr_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv]
  split
  · simp [stripe, Option.map_map, Function.comp_def, add_assoc]
  · rfl

lemma advance_nextLines (e) : p.advance m (s.ext e ∘ sendPos σ.get) =
    (p.nextLines m σ s).ext e := by
  funext z j
  simp only [advance, Function.comp_apply, Lines.ext, spot_next, nextSpot]
  split <;> rfl

lemma thin_nextLines {f} (v : p.Valid f) (hs : s.Thin) :
    (p.nextLines m σ s).Thin := by
  rintro ⟨z, c, i, j⟩ ⟨z', c', i', j'⟩ a h h'
  simp only [spot_next, nextSpot] at h h'
  split at h <;> [rename_i hc; contradiction]
  split at h' <;> [rename_i hc'; contradiction]
  have e := hs _ _ _ h h'
  rw [Prod.mk.injEq, Equiv.apply_eq_iff_eq] at e
  obtain ⟨eq, rfl⟩ := e
  have : i = i' := congrArg (·.2.2) eq
  subst i'
  have b := congrArg p.box eq
  rw [p.box_coord v _ _ hc.1, p.box_coord v _ _ hc'.1] at b
  have r : (z, c) = (z', c') := (v.bij m).1 (Prod.ext b (by rw [← hc.2, ← hc'.2, b]))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj r
  rfl

end Pattern

/-- Pull injectivity also on base level. -/
lemma Plan.base_inj {Y : Type} [AddCommGroup Y] (p : Plan g k D D' B Y)
    (inj : Function.Injective p.pullNode) :
    Function.Injective (fun z : CellBase g B × g.C =>
      ((p.pull z.1 z.2).1, (p.pull z.1 z.2).2.2)) := by
  let loc (z : CellBase g B × g.C) := ((z.1, -(p.pull z.1 z.2).2.1), z.2)
  intro a b e
  have h : loc a = loc b := by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    apply inj
    simp [Plan.pullNode, loc, e1, e2]
  exact congrArg (fun z => (z.1.1, z.2)) h

end LineSec

/-! ## 3. Auction (`Press/Auction.lean`) -/

section AuctionSec

open scoped Classical

/-- Data for the simultaneous transaction. -/
structure Auction (g : Shape) (k : ℕ) (D D' B Y J : Type) [AddCommGroup Y]
    (cap : ℕ) where
  row : Packed k D B Y J
  net : Pattern g k D D' B Y
  seller : Seller g k D J cap
  good : row.web.Good
  valid : net.Valid row.graph

variable {g : Shape} {k : ℕ} {D D' B Y J : Type} [AddCommGroup Y] {cap : ℕ}

/-- Risk for arithmetic cut: cable bits `W` plus sum of box risks (total demand `2W`). -/
def risk (N W : ℕ) := W + (N + 1) * (2 * W)

namespace Auction

variable (x : Auction g k D D' B Y J cap)

/-- Transaction panel at box. -/
def panel (b) := x.seller (x.net.tile x.row b)

/-- Ticket vector. -/
abbrev Offers (g : Shape) (B Y : Type) (cap : ℕ) := Box g B Y → Key g cap

/-- Tickets individually valid. -/
def accepts (z : Offers g B Y cap) : Prop :=
  ∀ b, (x.panel b).valid (z b)

/-- Fix tickets. -/
def exchange (z : Offers g B Y cap) : Exchange g k D D' B Y J :=
  ⟨x.row, x.net, fun b => (x.panel b).sheet (z b), x.good, x.valid⟩

section

variable [Fintype D]

/-- Transaction properties in each box. -/
def Backed (N L H T : ℕ) : Prop :=
  ∀ b, (x.panel b).Good N L H T (x.net.tile x.row b)

lemma backed {N L H T : ℕ} (o : Honest N L H T x.seller)
    (small : x.row.Small)
    (mn : ∀ b, N * mass (x.net.tile x.row b).req ≤ cap)
    (mt : ∀ b, T * mass (x.net.tile x.row b).req ≤ cap) :
    x.Backed N L H T :=
  fun b => o _ (x.net.small x.row small b) (mn b) (mt b)

end

variable [Fintype B] [Fintype Y]

/-- Aggregate low counter. -/
def lo (z : Offers g B Y cap) := ∑ b, (z b).lo.val

/-- Aggregate high counter. -/
def hi (z : Offers g B Y cap) := ∑ b, (z b).hi.val

/-- Total exponent change from tickets. -/
def change (z : Offers g B Y cap) : ℤ := ∑ b, (z b).exponent.val

/-- Tickets valid and meet cut. -/
def Wins (budget : ℕ) (z : Offers g B Y cap) : Prop :=
  x.accepts z ∧ lo z ≤ budget ∧ hi z ≤ budget

variable [Fintype D] {N L H T : ℕ} (hx : x.Backed N L H T)
variable (e : B × Y × Vec k → J → ℕ)

/-- Box contributions multiplied. -/
def product (w) (z : Offers g B Y cap) :=
  ∏ b, (x.panel b).cash (exts e b) (x.row.cables w b) (z b)

/-- Global ticket contribution (product summed over old cable assignments). -/
def cash (z : Offers g B Y cap) :=
  ∑ w : x.row.input, x.product e w.val z

lemma fits (w : x.row.input) (b) :
    (x.net.tile x.row b).Fits (x.row.cables w.val b) := by
  intro i d hi
  rw [Tile.req, ite_eq_left hi]
  exact x.row.feed_ok x.good w.property _ _

include hx

lemma product_total (w : x.row.input) :
    ∑ z, x.product e w.val z =
      ∏ b, ((x.net.tile x.row b).eval (exts e b) (x.row.cables w.val b) : ℚ) := by
  simp_rw [← fun b => (hx b).total (exts e b) _ (x.fits w b)]
  rw [prod_sum_grid]
  have eq : grid (fun _ : Box g B Y => (univ : Finset (Key g cap))) = univ := by
    ext; simp
  rw [eq]; rfl

/-- Exact total before cut. -/
lemma total : ∑ z, x.cash e z = (x.row.eval e : ℚ) := by
  rw [x.net.tile_eval x.row x.valid, ← sum_attach x.row.input]
  push_cast
  unfold cash
  rw [sum_comm]
  exact sum_congr rfl fun w _ => x.product_total hx e w

/-- Combined balance certificate. -/
lemma balance : BalanceV3 L H (risk N x.row.web.W) lo hi (x.cash e) := by
  refine BalanceV3.sum (m := ∑ b, (N + 1) * mass (x.net.tile x.row b).req)
    (f := fun w : x.row.input => x.product e w.val) (fun w => ?_) ?_
  · exact BalanceV3.pi fun b => (hx b).balance (exts e b) (x.row.cables w.val b)
  · rw [Nat.card_eq_fintype_card, Fintype.card_coe, Row.card_input,
      Nat.clog_pow 2 _ (by decide : 1 < 2),
      ← mul_sum, x.net.sum_req x.row x.valid, x.good.sum_load]
    exact le_refl _

omit hx

/-- Express ticket contribution via the sheets contraction. -/
lemma cash_eq (z) :
    x.cash e z = if x.accepts z
      then 2 ^ change z * (x.row.contract (x.exchange z).sheet e : ℚ)
      else 0 := by
  unfold cash product
  split
  next hz =>
    rw [Row.contract, ← sum_attach x.row.input]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    unfold accepts at hz
    simp only [Panel.cash, hz, ite_true, prod_mul_distrib]
    have pow (s : Finset (Box g B Y)) :
        (2 : ℚ) ^ (∑ b ∈ s, (z b).exponent.val) =
          ∏ b ∈ s, 2 ^ (z b).exponent.val := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b s hb ih =>
        rw [sum_insert hb, prod_insert hb, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ih]
    rw [change, pow]
    rfl
  next hz =>
    obtain ⟨b, hb⟩ := not_forall.mp hz
    exact sum_eq_zero fun _ _ => prod_eq_zero (mem_univ b) (ite_eq_right hb)

include hx

variable [Fintype D'] {n : ℕ}

omit [Fintype B] [Fintype Y] [Fintype D'] in
lemma ok (z) (hz : x.accepts z) : (x.exchange z).OK :=
  fun b => (hx b).ok _ (hz b)

/-- Regroup and split digits. -/
lemma rewrite (z) (hz : x.accepts z)
    (digits : ∀ c, ((x.exchange z).batch c).pile * 2 < n) :
    x.cash e z = ∑ i : Cell g B Y → Fin n,
      2 ^ (change z + ↑(∑ c, (i c).val)) *
      (((x.exchange z).raw.digit i).eval ((x.exchange z).nextExt e) : ℚ) := by
  rw [x.cash_eq, ite_eq_left hz]
  have a := (x.exchange z).next (x.ok hx z hz) digits e
  change x.row.contract _ _ = _ at a
  rw [a]
  have eq : grid (fun _ : Cell g B Y => (univ : Finset (Fin n))) = univ := by
    ext; simp
  rw [eq, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← mul_assoc,
    zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]

/-- Approximate row by sum over winning tickets and digits of dyadic multiples of new rows. -/
lemma cut (budget goal : ℕ)
    (digits : ∀ z, x.accepts z → ∀ c, ((x.exchange z).batch c).pile * 2 < n)
    (low : goal + risk N x.row.web.W ≤ L * (budget + 1))
    (high : goal + L * risk N x.row.web.W ≤ H * (budget + 1)) :
    NearV3 goal (x.row.eval e : ℚ) (∑ z, if x.Wins budget z then
      ∑ i : Cell g B Y → Fin n,
        2 ^ (change z + ↑(∑ c, (i c).val)) *
        (((x.exchange z).raw.digit i).eval ((x.exchange z).nextExt e) : ℚ)
      else 0) := by
  rw [← x.total hx]
  have h := (x.balance hx e).cut budget low high
  refine Eq.mp (congrArg (NearV3 goal _) (sum_congr rfl ?_)) h
  intro z _
  by_cases hz : x.accepts z
  · rw [x.rewrite hx e z hz (digits z hz)]
    simp only [Wins, hz, true_and]
  · simp [Wins, hz, x.cash_eq]

end Auction

end AuctionSec

/-! ## 4. Block (`Press/Block.lean`) -/

section BlockSec

variable (c : Scale)

/-- High bits at start. -/
def hi := 20 * c.dp

/-- Block index bits. -/
def block := shield 2000 * c.dp

/-- Low bits. -/
def lo := c.dH - hi c - block c

/-- Low lane. -/
abbrev Stripe := Vec (lo c)

/-- Index within block. -/
abbrev Block := Vec (block c)

/-- Initial row lane. -/
abbrev First := Lane (hi c) (lo c)

/-- Letter width in bits. -/
def L := 2 ^ block c

lemma card_vector (n) : Nat.card (Vec n) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, card_vec]

lemma hi_add_block_le (c : Scale) : hi c + block c ≤ c.dH := by
  obtain ⟨_, _, _, _, _, _, _, aj, aH, _, _⟩ := c.levels
  unfold hi block
  rw [shield_eq]
  omega

lemma hi_add_lo_add_block (c : Scale) : c.dH = hi c + lo c + block c := by
  have h := hi_add_block_le c
  unfold lo
  omega

lemma lo_add_block_eq (c : Scale) : lo c + block c = c.qLog := by
  have h := hi_add_block_le c
  unfold hi at h
  unfold lo hi Scale.qLog
  omega

namespace Seed

/-- Linear split of prepared lane. -/
def split : c.Lane ≃+ First c × Block c :=
  let e : Fin c.dH ≃ (Fin (hi c) ⊕ Fin (lo c)) ⊕ Fin (block c) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_fin, Fintype.card_sum]
      exact hi_add_lo_add_block c)
  { toEquiv := (Equiv.arrowCongr e (Equiv.refl _)).trans
      ((Equiv.sumArrowEquivProdArrow ..).trans
        ((Equiv.sumArrowEquivProdArrow ..).prodCongr (Equiv.refl _)))
    map_add' := fun _ _ => rfl }

/-- High bits encode slice. -/
def slice : Vec (hi c) ≃ c.Slice :=
  Fintype.equivOfCardEq (by
    rw [card_vec, Fintype.card_fin, c.H_eq, c.q_pow, Scale.expDiv]
    · congr 1
      obtain ⟨_, _, _, _, _, _, _, aj, aH, _, _⟩ := c.levels
      unfold hi Scale.qLog
      omega
    · obtain ⟨_, _, _, _, _, _, _, aj, aH, _, _⟩ := c.levels
      unfold Scale.qLog
      omega)

/-- Index chunk bits by low lane and index within block. -/
def grid : Stripe c × Block c ≃ Fin c.q :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, card_vec, card_vec, Fintype.card_fin, ← pow_add, c.q_pow,
      lo_add_block_eq c])

/-- Choice of lane decoding we will give for `Feedback`. -/
def unlane : c.Unlane :=
  (split c).toEquiv.trans ((Equiv.prodAssoc ..).trans ((slice c).prodCongr (grid c)))

/-- Basic letter encoding. -/
def basic : (Block c → Bool) ≃ Fin (2 ^ L c) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin]; simp [Block, L])

/-- Zero-preserving letter encoding. -/
def blockEquiv : (Block c → Bool) ≃ Fin (2 ^ L c) :=
  (basic c).trans (Equiv.swap ((basic c) (fun _ => false)) ⟨0, by positivity⟩)

lemma zero : ((blockEquiv c) (fun _ => false)).val = 0 := by simp [blockEquiv]

/-- Decode a letter. -/
def bit (x : ℕ) : Block c → Bool :=
  if h : x < 2 ^ L c then (blockEquiv c).symm ⟨x, h⟩ else fun _ => false

lemma bit_ok {x} (hx : x < 2 ^ L c) : (blockEquiv c (bit c x)).val = x := by simp [bit, hx]

lemma bit_put (v) : bit c (blockEquiv c v).val = v := by simp [bit]

lemma bit_zero : bit c 0 = fun _ => false := (zero c ▸ bit_put c _)

end Seed

/-- Exterior letter (given chunk and low index). -/
def air {c : Scale} (x : c.Exterior) (a : c.Outer) (s : Stripe c) : ℕ :=
  (Seed.blockEquiv c (fun b => x a (Seed.grid c (s, b)))).val

namespace Seed

variable {c : Scale} (g : c.Prepared)

open scoped Classical
open Scale (Dir)

/-- Initial line assignment via prepared chunk assignment. -/
def lines : Lines c.Outer (Fin g.n) Unit (hi c) (lo c) :=
  fun v h _ => Function.extend g.pin (fun a => some (a, 0)) (fun _ => none) (v, slice c h)

lemma thin : (lines g).Thin := by
  have identify {z a t} (e : (lines g).spot z = some (a, t)) :
      z = (((g.pin a).1, (slice c).symm (g.pin a).2, t), ()) := by
    rcases z with ⟨⟨v, h, s⟩, _⟩
    dsimp only [Lines.spot, lines, Function.extend] at e
    split at e
    next h' =>
      simp only [Option.map_some, zero_add, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp [h'.choose_spec]
    next => contradiction
  rintro z z' ⟨a, t⟩ e e'
  exact (identify e).trans (identify e').symm

/-- Reading letter bit gives corresponding prepared input bit. -/
lemma input (x) (z : Fin g.n × First c) (b) :
    bit c ((lines g).ext (air x) z ()) b =
      g.input (unlane c) x z.1 ((split c).symm (z.2, b)) := by
  simp only [Lines.ext, Lines.spot, lines, Scale.Prepared.input, unlane,
    Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
    AddEquiv.apply_symm_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_apply, Prod.map]
  unfold Function.extend
  split
  · simp [air, bit_put]
  · exact congrFun (bit_zero c) b

end Seed

end BlockSec

/-! ## 5. Buses (`Press/Buses.lean`) -/

section BusesSec

namespace Circuit

-- choose the canonical Fin representation
scoped instance : Bus (ZMod 2) := inferInstanceAs (Bus (Fin 2))

scoped instance : Finite (Bus.Pin (ZMod 2)) := inferInstanceAs (Finite (Bus.Pin (Fin 2)))

lemma width_bit : width (ZMod 2) = 1 := by
  change width (Fin 2) = 1
  rw [width_fin]
  decide

variable (a : Alphabet)

/-- Bus when working with abstract alphabets as data (site, direction etc.). -/
instance : Bus a.ty := Bus.equiv (Finite.equivFin a.ty)

instance : Finite (Bus.Pin a.ty) := inferInstanceAs (Finite (Bus.Pin (Fin (Nat.card a.ty))))

lemma width_alpha : width a.ty = Nat.clog 2 (Nat.card a.ty) := by
  change width (Fin (Nat.card a.ty)) = _
  exact width_fin (Nat.card a.ty)

variable (g : Shape) (k : ℕ) (D D' B X H : Type)

def frameEquiv : Frame D B X ≃ (B → Port D → B × X) where
  toFun f := f.dart
  invFun d := ⟨d⟩
  left_inv f := by cases f; rfl
  right_inv _ := rfl

instance [Bus B] [Bus X] : Bus (Frame D B X) :=
  Bus.equiv (frameEquiv D B X)

instance [Finite D] [Finite B] [Bus B] [Finite (Bus.Pin B)] [Bus X] [Finite (Bus.Pin X)] :
    Finite (Bus.Pin (Frame D B X)) :=
  inferInstanceAs (Finite (Bus.Pin (B → Port D → B × X)))

def layoutEquiv :
    Layout g k D ≃ (Vec k → Bool) × (Vec k → g.S) × (Vec k → Port D → g.S) where
  toFun l := (l.active, l.body, l.exit)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv l := by cases l; rfl
  right_inv _ := rfl

instance : Bus (Layout g k D) :=
  Bus.equiv (layoutEquiv g k D)

instance [Finite D] : Finite (Bus.Pin (Layout g k D)) :=
  inferInstanceAs
    (Finite (Bus.Pin ((Vec k → Bool) × (Vec k → g.S) × (Vec k → Port D → g.S))))

def routesEquiv :
    Routes g k D D' ≃ (Vec k → Port D → Trace g D') × (g.A → Trace g D') where
  toFun r := (r.old, r.supply)
  invFun p := ⟨p.1, p.2⟩
  left_inv r := by cases r; rfl
  right_inv _ := rfl

instance [Bus D'] : Bus (Routes g k D D') :=
  Bus.equiv (routesEquiv g k D D')

instance [Finite D] [Bus D'] [Finite (Bus.Pin D')] :
    Finite (Bus.Pin (Routes g k D D')) :=
  inferInstanceAs
    (Finite (Bus.Pin ((Vec k → Port D → Trace g D') × (g.A → Trace g D'))))

def localEquiv :
    Local g k D D' H ≃
      (g.R → Layout g k D) ×
      (Vec k → g.R) ×
      (Bool → g.L → Port D' → H × g.L) ×
      (Bool → g.L → g.C → H × g.R × g.S) ×
      (Bool → g.R → Routes g k D D') where
  toFun l := (l.layout, l.owner, l.dart, l.pull, l.routes)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv l := by cases l; rfl
  right_inv _ := rfl

instance [Bus D'] [Bus H] : Bus (Local g k D D' H) :=
  Bus.equiv (localEquiv g k D D' H)

instance [Finite D] [Finite D'] [Bus D'] [Finite (Bus.Pin D')]
    [Bus H] [Finite (Bus.Pin H)] :
    Finite (Bus.Pin (Local g k D D' H)) := by
  let _ : Finite (Bus.Pin (g.R → Layout g k D)) := inferInstance
  let _ : Finite (Bus.Pin (Vec k → g.R)) := inferInstance
  let _ : Finite (Bus.Pin (Bool → g.L → Port D' → H × g.L)) := inferInstance
  let _ : Finite (Bus.Pin (Bool → g.L → g.C → H × g.R × g.S)) := inferInstance
  let _ : Finite (Bus.Pin (Bool → g.R → Routes g k D D')) := inferInstance
  exact inferInstanceAs (Finite (Bus.Pin
    ((g.R → Layout g k D) ×
     (Vec k → g.R) ×
     (Bool → g.L → Port D' → H × g.L) ×
     (Bool → g.L → g.C → H × g.R × g.S) ×
     (Bool → g.R → Routes g k D D'))))

def planEquiv :
    Plan g k D D' B X ≃
      Frame D' (CellBase g B) X ×
      (CellBase g B → g.C → BoxBase g B × X × g.S) ×
      (BoxBase g B → Routes g k D D') where
  toFun p := (p.graph, p.pull, p.routes)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv p := by cases p; rfl
  right_inv _ := rfl

instance [Bus D'] [Bus B] [Bus X] : Bus (Plan g k D D' B X) :=
  Bus.equiv (planEquiv g k D D' B X)

instance [Finite D] [Finite D'] [Bus D'] [Finite (Bus.Pin D')]
    [Finite B] [Bus B] [Finite (Bus.Pin B)] [Bus X] [Finite (Bus.Pin X)] :
    Finite (Bus.Pin (Plan g k D D' B X)) :=
  inferInstanceAs (Finite (Bus.Pin
    (Frame D' (CellBase g B) X ×
     (CellBase g B → g.C → BoxBase g B × X × g.S) ×
     (BoxBase g B → Routes g k D D'))))

def patternEquiv :
    Pattern g k D D' B X ≃
      (BoxBase g B → Layout g k D) ×
      (B → Vec k → g.R) ×
      (Bool → Plan g k D D' B X) where
  toFun p := (p.layout, p.owner, p.plan)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv p := by cases p; rfl
  right_inv _ := rfl

instance [Bus D'] [Bus B] [Bus X] : Bus (Pattern g k D D' B X) :=
  Bus.equiv (patternEquiv g k D D' B X)

instance [Finite D] [Finite D'] [Bus D'] [Finite (Bus.Pin D')]
    [Finite B] [Bus B] [Finite (Bus.Pin B)] [Bus X] [Finite (Bus.Pin X)] :
    Finite (Bus.Pin (Pattern g k D D' B X)) :=
  inferInstanceAs (Finite (Bus.Pin
    ((BoxBase g B → Layout g k D) ×
     (B → Vec k → g.R) ×
     (Bool → Plan g k D D' B X))))

end Circuit

end BusesSec

/-! ## 6. Seed (`Press/Seed.lean`) -/

section SeedSec

namespace Seed

open scoped Classical
open Scale (Dir)

variable {D : Type}

/-- Prepared sign table type. -/
abbrev Truth :=
  (Dir → Bool) → (Dir → Bool) → Bool → ZMod 2 → Bool → SignType

/-- Fixed gate parameters: truth table, block shifts along incoming directions, lane bit
index. -/
abbrev Params (c : Scale) := Truth × (Dir → Block c) × Fin c.dH

variable {c : Scale} (e : Dir ↪ D) (g : c.Prepared)

/-- Parameters by base. -/
def params (v : Fin g.n) : Params c :=
  (g.sign v, fun d => (split c (g.shift d ((g.step d).symm v))).2, g.coord v)

/-- Cable width (zero padded). -/
def size (c : Scale) (d : D) := if d ∈ Set.range e then L c else 0

/-- Gate also uses the one flag bit depending on `j`, and new lane. -/
def gate (p : Params c) (flag : Bool) (y : First c) : Gate D Unit where
  w a := size e c a.1
  sign u x :=
    ∏ b : Block c, (p.1 (fun d => bit c (x (e d, true)) (b + p.2.1 d))
      (fun d => bit c (x (e d, false)) b) (bit c (u ()) b)
      ((split c).symm (y, b) p.2.2) flag : ℤ)

/-- Prepared direction (arbitrary on padding). -/
def dir (d : D) : Dir := Function.invFun e d

/-- Forget block shifts (handled by gate); pad to direction set `D` with unused directions,
width zero. -/
def graph : Frame D (Fin g.n) (First c) where
  dart v a :=
    let d := dir e a.1
    if a.2 then
      let u := (g.step d).symm v
      (u, (split c (g.shift d u)).1)
    else (g.step d v, (split c (g.shift d v)).1)

variable (j : c.GraphIndex)

/-- Starting row at exponent. -/
def row : Row D (Fin g.n) (First c) Unit where
  graph := graph e g
  gate z := gate e (params g z.1) (g.flag z.1 j) z.2

lemma good : (row e g j).web.Good := by
  refine ⟨?_, fun z a => rfl⟩
  change (graph e g).Good
  rintro ⟨d, _ | _⟩ z <;> simp [Frame.send, rev, graph, ← add_assoc, lane_sq]

lemma small : (row e g j).Small := by
  intro z u x
  dsimp only [row, gate]
  rw [abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun b _ => ?_
  exact (show ∀ s : SignType, |(s : ℤ)| ≤ 1 by intro s; cases s <;> decide) _

/-- Unpack cables to prepared assignment. -/
def bits (x : Cable D (Fin g.n) (First c) → ℕ) : g.Cables :=
  fun v l d => bit c (x ((v, (split c l).1), e d)) (split c l).2

lemma inc (x z b d) :
    g.incoming (bits e g x) z.1 ((split c).symm (z.2, b)) d =
      bit c ((graph e g).feed x z (e d, true)) (b + (params g z.1).2.1 d) := by
  have h : dir e (e d) = d := Function.leftInverse_invFun e.injective d
  simp [Scale.Prepared.incoming, bits, Frame.feed, Frame.send, graph, h, params, add_comm z.2]

/-- Product over block indeed realized. -/
lemma at_block (airdata x z) :
    (((row e g j).gate z).sign ((lines g).ext (air airdata) z) ((row e g j).graph.feed x z) : ℚ) =
      ∏ b, (g.atCell (unlane c) airdata j (bits e g x) z.1 ((split c).symm (z.2, b)) : ℚ) := by
  dsimp only [row, gate]
  push_cast
  refine prod_congr rfl fun b _ => ?_
  rw [input, Scale.Prepared.atCell, funext (inc e g x z b)]
  have out : bits e g x z.1 ((split c).symm (z.2, b)) = fun d =>
      bit c ((graph e g).feed x z (e d, false)) b := by
    funext d; simp [bits, Frame.feed]
  rw [out]
  rfl

variable [Fintype D]

lemma sum_size (c : Scale) : ∑ d, size e c d = 6 * L c := calc
  _ = ∑ d ∈ univ.map e, size e c d := by
    symm
    refine sum_subset (subset_univ _) fun d _ h => ?_
    rw [size, ite_eq_right]
    simpa using h
  _ = _ := by
    rw [sum_map]
    simp [size, Dir]

lemma load (z) : (row e g j).web.load z = 12 * L c := by
  rw [Fabric.load, sum_port]
  dsimp only [Row.web, row, gate]
  rw [sum_size]
  omega

lemma W : (row e g j).web.W = g.n * (Fintype.card (First c) * (6 * L c)) := by
  simp [Fabric.W, row, Row.web, gate, sum_size, mul_assoc]

lemma reindex : Reindex (row e g j).input univ (bits e g) where
  maps _ _ := mem_univ _
  inj x hx y hy eq := by
    funext ⟨z, d⟩
    have hx' := mem_page.mp hx (z, d)
    have hy' := mem_page.mp hy (z, d)
    dsimp only [Row.width, row, Row.web, gate, size] at hx' hy'
    by_cases h : d ∈ Set.range e
    · rw [ite_eq_left h] at hx' hy'
      obtain ⟨d, rfl⟩ := h
      have hbits : bit c (x (z, e d)) = bit c (y (z, e d)) := by
        funext b
        simpa [bits] using congrFun (congrFun (congrFun eq z.1) ((split c).symm (z.2, b))) d
      rw [← bit_ok c hx', ← bit_ok c hy', hbits]
    · rw [ite_eq_right h, pow_zero] at hx' hy'
      omega
  card := by
    rw [Row.card_input, W, card_univ,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_congr (split c).toEquiv]
    rw [← pow_mul, ← pow_mul]
    simp [Block, L, Dir, mul_comm, mul_left_comm, mul_assoc]

/-- Row value equals prepared coefficient by reindexing. -/
theorem eval (x) :
    ((row e g j).eval ((lines g).ext (air x)) : ℚ) = g.coeff (unlane c) x j := by
  rw [Row.eval, Scale.Prepared.coeff]
  push_cast
  apply (reindex e g j).sum
  intro w _
  simp_rw [at_block]
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun v _ => ?_
  have t := Equiv.prod_comp (split c).symm.toEquiv
    (fun l => (g.atCell (unlane c) x j (bits e g w) v l : ℚ))
  rw [Fintype.prod_prod_type] at t
  exact t

lemma card_truth : Nat.card Truth ≤ 2 ^ shield 65536 := by
  unfold Truth Dir
  have hsign : Nat.card SignType = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hbool : Nat.card Bool = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hzmod : Nat.card (ZMod 2) = 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  simp only [Nat.card_fun, Nat.card_fin, hsign, hbool, hzmod, ← pow_mul]
  rw [shield_eq]
  calc (3 : ℕ) ^ (2 * 2 * 2 * 2 ^ 6 * 2 ^ 6)
      ≤ (2 ^ 2) ^ (2 * 2 * 2 * 2 ^ 6 * 2 ^ 6) := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ (2 * (2 * 2 * 2 * 2 ^ 6 * 2 ^ 6)) := by rw [← pow_mul]
    _ = 2 ^ 65536 := congrArg (2 ^ ·) (by decide)

end Seed

end SeedSec

/-! ## 7. Format (`Press/Format.lean`) -/

section FormatSec

open scoped Circuit

/-- Row format: high bits, growth factor `progress`, bases, directions, socket names. -/
structure Format (c : Scale) where
  n : ℕ
  high : n ≤ hi c
  progress : ℕ
  started : progress ≥ 1
  early : progress ≤ c.p
  B : Type
  [fin : Fintype B]
  [bus : Bus B]
  [pins : Finite (Bus.Pin B)]
  bases : Nat.card B ≤ progress * c.graphSize
  bus_size : width B ≤ progress * c.h ^ 2
  D : Alphabet
  dirs : Nat.card D.ty ≤ c.M
  J : Alphabet
  slots : Nat.card J.ty ≤ progress

instance {c : Scale} (f : Format c) : Fintype f.B := f.fin
instance {c : Scale} (f : Format c) : Bus f.B := f.bus
instance {c : Scale} (f : Format c) : Finite (Bus.Pin f.B) := f.pins

namespace Format

variable {c : Scale} (f : Format c)

/-- Per-position load bound. -/
def loadCap := f.progress * c.p ^ shield 2001

/-- Bits for encoding a gate. -/
def codeBits := f.progress * c.p ^ 20

/-- Lane. -/
abbrev X := Lane f.n (lo c)

/-- Public wiring in this format. -/
abbrev Graph := Frame f.D f.B f.X

/-- Exterior line routing in this format. -/
abbrev Lines := Press.Lines c.Outer f.B f.J f.n (lo c)

/-- Row in this format. -/
abbrev Row := Press.Row f.D f.B f.X f.J

end Format

variable {c : Scale}

/-- Layer's geometry instruction. `τ` is a large structural constant. -/
structure Turn (f : Format c) where
  τ : ℕ
  ample : τ ≥ shield 1000000
  small : τ ≤ c.M
  room : τ ^ shield 100 * f.progress ≤ c.p
  g : Shape
  sites : Nat.card g.S.ty ≤ τ
  edges : Nat.card g.A.ty ≤ τ
  copies : Nat.card g.R.ty ≤ τ
  hosts : Nat.card g.L.ty ≤ τ
  seats : Nat.card g.C.ty ≤ τ
  labels : Nat.card g.T.ty ≤ τ
  /-- New directions. -/
  D : Alphabet
  dirs : Nat.card D.ty ≤ c.M
  k : ℕ
  pack : 2 ^ k ≤ τ
  /-- Remaining high bits after splitting off `k` pack bits. -/
  h : ℕ
  eqn : f.n = h + k
  stencil : Stencil g k f.D D
  paths : Nat.card stencil.H.ty ≤ τ
  length (i) : (stencil.path i).length ≤ τ

namespace Turn

variable {f : Format c} (t : Turn f)

lemma high : t.h ≤ f.n := by have := t.eqn; omega

lemma k_le : t.k ≤ t.τ := Nat.lt_two_pow_self.le.trans t.pack

/-- New lane. -/
abbrev Y := Lane t.h (lo c)

/-- Packed old lane. -/
abbrev Z := t.Y × Vec t.k

/-- Old row in packed coordinates. -/
abbrev Packed := Row f.D f.B t.Z f.J

/-- Box bases. -/
abbrev Boxes := BoxBase t.g f.B

/-- Cell bases. -/
abbrev Cells := CellBase t.g f.B

/-- Individual box. -/
abbrev Box := t.Boxes × t.Y

/-- Individual cell. -/
abbrev Cell := t.Cells × t.Y

/-- New socket names. -/
abbrev Slots := More t.g t.k f.J

/-- Pattern type for the move. -/
abbrev Pat := Pattern t.g t.k f.D t.D f.B t.Y

/-- Short-deck mixer index. -/
abbrev Index := Fin (Mix.rounds f.n t.k (lo c))

/-- Mixer by deck index. -/
def mix (i : t.Index) := Mix.deck t.eqn (lo c) i

/-- One step in growth accounting. -/
def next : Format c where
  n := t.h
  high := t.high.trans f.high
  progress := t.τ ^ shield 100 * f.progress
  started := by
    have hτ : 1 ≤ t.τ := by have := t.ample; rw [shield_eq] at this; omega
    exact Nat.mul_pos (one_le_pow₀ hτ) f.started
  early := t.room
  B := t.Cells
  bases := by
    have hτ : 1 ≤ t.τ := by have := t.ample; rw [shield_eq] at this; omega
    have hpow : t.τ ≤ t.τ ^ shield 100 := by
      simpa using Nat.pow_le_pow_right hτ (show 1 ≤ shield 100 by rw [shield_eq]; decide)
    change Nat.card (f.B × t.g.L.ty) ≤ _
    rw [Nat.card_prod]
    calc Nat.card f.B * Nat.card t.g.L.ty
        ≤ (f.progress * c.graphSize) * t.τ := Nat.mul_le_mul f.bases t.hosts
      _ = t.τ * (f.progress * c.graphSize) := by ring
      _ ≤ t.τ ^ shield 100 * (f.progress * c.graphSize) := Nat.mul_le_mul_right _ hpow
      _ = t.τ ^ shield 100 * f.progress * c.graphSize := by ring
  bus_size := by
    have hτ : 1000000 ≤ t.τ := by have := t.ample; rwa [shield_eq] at this
    have h1τ : 1 + t.τ ≤ t.τ ^ 2 := by nlinarith
    have hpow : t.τ ^ 2 ≤ t.τ ^ shield 100 :=
      Nat.pow_le_pow_right (by omega) (by rw [shield_eq]; decide)
    have hα : width t.g.L.ty ≤ Nat.card t.g.L.ty := by
      rw [Circuit.width_alpha]
      exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    have hph : 0 < f.progress * c.h ^ 2 :=
      Nat.mul_pos f.started (pow_pos c.h_pos 2)
    change width (f.B × t.g.L.ty) ≤ _
    rw [width_prod]
    calc width f.B + width t.g.L.ty
        ≤ f.progress * c.h ^ 2 + t.τ := Nat.add_le_add f.bus_size (hα.trans t.hosts)
      _ ≤ f.progress * c.h ^ 2 + t.τ * (f.progress * c.h ^ 2) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hph) _
      _ = (1 + t.τ) * (f.progress * c.h ^ 2) := by ring
      _ ≤ t.τ ^ shield 100 * (f.progress * c.h ^ 2) :=
          Nat.mul_le_mul_right _ (h1τ.trans hpow)
      _ = t.τ ^ shield 100 * f.progress * c.h ^ 2 := by ring
  D := t.D
  dirs := t.dirs
  J := alphabet t.Slots
  slots := by
    have hτ : 1 ≤ t.τ := by have := t.ample; rw [shield_eq] at this; omega
    have hpow : t.τ ^ 2 ≤ t.τ ^ shield 100 :=
      Nat.pow_le_pow_right hτ (by rw [shield_eq]; decide)
    change Nat.card (t.g.C.ty × Vec t.k × f.J.ty) ≤ _
    rw [Nat.card_prod, Nat.card_prod, card_vector]
    calc Nat.card t.g.C.ty * (2 ^ t.k * Nat.card f.J.ty)
        ≤ t.τ * (t.τ * f.progress) :=
          Nat.mul_le_mul t.seats (Nat.mul_le_mul t.pack f.slots)
      _ = t.τ ^ 2 * f.progress := by ring
      _ ≤ t.τ ^ shield 100 * f.progress := Nat.mul_le_mul_right _ hpow

lemma progress_next : t.next.progress = t.τ ^ shield 100 * f.progress := rfl

end Turn

namespace Circuit

lemma width_vec (n) : width (Vec n) = n := by
  unfold Vec
  rw [width_fun, Nat.card_fin, width_bit, mul_one]

end Circuit

/-- Cost envelope at a given grade of `p`-polynomial overhead. -/
def toll (c : Scale) (grade : ℕ) := c.E / c.H * 2 ^ (grade * c.dp)

end FormatSec

end Conjectures.Bsd.UpperSsFlatsBarrierV3.Press
