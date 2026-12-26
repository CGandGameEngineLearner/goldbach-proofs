import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Balance
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P01LaneNetPatternTechnique
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P03WalshPageTilePackScore

/-!
Ported with Apache-2.0 attribution from `openai/math` at commit
`25d68c071b4859f800ddbe07a3d51f37830104d2`:
`OAI/NumberTheory/HeckeWeil/Flats/Press/{Sale,Offer}.lean`.
-/

noncomputable section

open Finset
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.PatchUpperFaithfulV3.V3

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3.Press

/-! ## 1. Sale -/
section SaleSec

open scoped Classical

variable {g : Shape} {k : ℕ} {D J : Type}

/-- Market for use with stamps. -/
abbrev Market.listing (m : Market) : Stamp.Market where
  S := m.S
  A := m.A
  edge := m.endpt
  cost := m.cost
  nn a := (m.pos a).le
  size := m.size
  connected P h x y hx := m.connected x P hx (fun a => (h a (m.pos a)).mp) y
  ε := m.ε
  pos := m.εpos

/-- Demand wire index (old pin). -/
abbrev Demand (k : ℕ) (D : Type) := Vec k × Port D

/-- Stamp ticket indices (as opposed to job keys). -/
abbrev Key (g : Shape) (cap : ℕ) := Stamp.Key g.A cap cap

/-- Ticket fee data used in geometry. -/
def fee {cap : ℕ} (x : Key g cap) : Fee g :=
  ⟨fun a => (x.width a).val, x.lo.val + x.hi.val⟩

namespace Tile

variable (t : Tile g k D J)

/-- Stamp request (no marks). -/
def order : Stamp.Request g.S (Demand k D) where
  edge p b := if b then t.layout.exit p.1 p.2 else t.layout.body p.1
  width p := t.req p.1 p.2
  mark := 0

/-- Copies at body sites of old cable data; we'll enforce equality via demand wires. -/
abbrev Alpha := ∀ p, Bits (t.order.width p)

/-- Set copies to zero. -/
def nil : t.Alpha := fun _ _ => false

/-- Encode cable data on demands. -/
def words (x : Request k D) : t.Alpha := fun p => bits _ (x p.1 p.2)

/-- Read back demand data as old pins. -/
def digits (a : t.Alpha) : Request k D := fun i d => ofBits (a (i, d))

/-- Demand pins: `α` at bodies, cable data at exits. -/
def pins (x : Request k D) (a : t.Alpha) : Stamp.Pins t.order.width :=
  fun p b => if b then t.words x p else a p

/-- Body site of demand. -/
def station (p : Demand k D) := t.layout.body p.1

/-- Product of old gates placed at site `s`. -/
def factor (s : g.S) (e : PackExt k J) (a : t.Alpha) : ℤ :=
  ∏ i, if t.layout.body i = s then t.slotSign e (t.digits a) i else 1

lemma slot_small (h : t.Small) (e x i) : |t.slotSign e x i| ≤ 1 := by
  unfold slotSign; split
  · exact h _ _ _
  · simp

lemma eval_small (h : t.Small) (e x) : |t.eval e x| ≤ 1 := by
  rw [eval, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => t.slot_small h ..

lemma factor_small (h : t.Small) (s e a) : |t.factor s e a| ≤ 1 := by
  rw [factor, abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => ?_
  split
  · exact t.slot_small h ..
  · simp

lemma prod_factor (e a) : ∏ s, t.factor s e a = t.eval e (t.digits a) := by
  unfold factor
  rw [prod_comm]
  simp [eval]

lemma factor_congr (s) {e e' : PackExt k J} {a a' : t.Alpha}
    (he : ∀ i, t.layout.active i → t.layout.body i = s → e i = e' i)
    (ha : ∀ p, t.station p = s → a p = a' p) :
    t.factor s e a = t.factor s e' a' := by
  refine prod_congr rfl fun i _ => ?_
  unfold slotSign
  split <;> [rename_i h; rfl]
  split <;> [rename_i v; rfl]
  rw [he i v h]
  have eq : t.digits a i = t.digits a' i := by
    funext d; unfold digits; rw [ha (i, d) h]
  rw [eq]

lemma pins_congr (s) {x x' : Request k D} {a a' : t.Alpha}
    (hx : ∀ i d, t.layout.active i → t.layout.exit i d = s → x i d = x' i d)
    (ha : ∀ p, t.station p = s → a p = a' p) (p b) (hp : t.order.edge p b = s) :
    t.pins x a p b = t.pins x' a' p b := by
  cases b
  · exact ha p hp
  · by_cases h : t.layout.active p.1
    · simp [pins, words, hx p.1 p.2 h hp]
    · funext i
      have : t.order.width p = 0 := by simp [order, req, h]
      have := i.isLt
      omega

lemma ask (x a) :
    Stamp.ask (t.pins x a) = if a = t.words x then 1 else 0 := by
  simp [Stamp.ask, pins, funext_iff]

/-- Data fit demand widths at active positions. -/
def Fits (x : Request k D) : Prop :=
  ∀ i d, t.layout.active i → x i d < 2 ^ t.req i d

lemma recovery {x} (hx : t.Fits x) (e) :
    t.eval e (t.digits (t.words x)) = t.eval e x := by
  refine prod_congr rfl fun i _ => ?_
  unfold slotSign
  split <;> [rename_i v; rfl]
  rw [show t.digits (t.words x) i = x i from
    funext fun d => ofBits_bits _ (hx i d v)]

variable [Fintype D]

lemma mass_order : t.order.mass = mass t.req := by
  rw [Stamp.Request.mass, Fintype.sum_prod_type]
  exact add_zero _

lemma card_alpha : #(univ : Finset t.Alpha) = 2 ^ mass t.req := by
  rw [← mass_order, Stamp.Request.mass, show t.order.mark = 0 from rfl, add_zero,
    card_univ, ← Nat.card_eq_fintype_card]
  exact card_words _

lemma quote {z} (h : Quote t.layout t.req z) : Stamp.Quote g.market.listing t.order z := by
  refine ⟨h.1, fun p y _ ok _ => ?_⟩
  rw [Fintype.sum_prod_type, show t.order.mark = 0 from rfl, Nat.cast_zero, zero_mul, add_zero]
  exact h.2 p (fun a => ok a (g.market.pos a))

end Tile

/-- Ticket validity and node tables, giving one sheet per ticket. -/
structure Panel (g : Shape) (k : ℕ) (D J : Type) (cap : ℕ) where
  valid : Key g cap → Prop
  node : Key g cap → g.S → PackExt k J → Request k D → (Port g.A → ℕ) → ℤ

namespace Panel

variable {cap : ℕ} (p : Panel g k D J cap)

/-- Transaction outcome for ticket. -/
def sheet (a : Key g cap) : Sheet g k D J := ⟨fee a, p.node a⟩

/-- Ticket contribution. -/
def cash (e : PackExt k J) (x : Request k D) (a : Key g cap) : ℚ :=
  if p.valid a then 2 ^ a.exponent.val * (p.sheet a).eval e x else 0

/-- Valid tickets produce well-behaved sheets; summing contributions recovers the tile on
fitting inputs; balance certificate supports later cutting. -/
structure Good [Fintype D] (N L H B : ℕ) (t : Tile g k D J) : Prop where
  fair a : p.valid a → Fair N B t.layout t.req (fee a)
  ok a : p.valid a → Sheet.OK t (p.sheet a)
  total (e x) : t.Fits x → ∑ a, p.cash e x a = (t.eval e x : ℚ)
  balance (e x) : BalanceV3 L H ((N + 1) * mass t.req) (fun a => a.lo.val)
    (fun a => a.hi.val) (p.cash e x)

end Panel
end SaleSec

/-! ## 2. Offer -/
section OfferSec

namespace Tile

open scoped Classical

variable {g : Shape} {k : ℕ} {D J : Type} {cap : ℕ}

/-- At `s` prepare supply data for the stamp. For incident supplies, use a pin at `s`. -/
def pickup (z : Key g cap) (s : g.S) (y : Port g.A → ℕ) : Stamp.Load z :=
  fun a => bits _ (y (a, decide (g.market.endpt a true = s)))

lemma pickup_congr (z : Key g cap) (s) {y y' : Port g.A → ℕ}
    (hy : ∀ i p, g.market.endpt i p = s → y (i, p) = y' (i, p)) (a b)
    (ha : g.market.endpt a b = s) :
    pickup z s y a = pickup z s y' a := by
  have h : g.market.endpt a (decide (g.market.endpt a true = s)) = s := by
    by_cases e : g.market.endpt a true = s
    · simp [e]
    · cases b
      · simpa [e]
      · contradiction
  unfold pickup; rw [hy a _ h]

lemma pickup_both (z : Key g cap) (L : Stamp.Load z) (s) :
    pickup z s (fun p => ofBits (L p.1)) = L := funext fun _ => bits_ofBits _

variable (t : Tile g k D J) (F : Stamp.Form g.S g.A t.order.width cap cap)

/-- Site value before summing over copies. -/
def branch (z : Key g cap) (s) (e x) (L : Stamp.Load z) (a : t.Alpha) :=
  t.factor s e a * (F.digit z (t.pins x a) L s : ℤ)

variable [Fintype D]

/-- Construct node tables: old gates at that site times stamp digit, summed over `α`-data
there. -/
def panel : Panel g k D J cap where
  valid := F.valid
  node z s e x y := ∑ a ∈ restricted t.station t.nil s,
    t.branch F z s e x (pickup z s y) a

variable {N L H B : ℕ} (h : Stamp.Sound g.market.listing t.order N L H B F)
include h

lemma panel_ok (hs : t.Small) (z : Key g cap) (hz : F.valid z) :
    Sheet.OK t ((t.panel F).sheet z) where
  bound s e x y := by
    dsimp only [Panel.sheet, panel]
    calc
      _ ≤ ∑ _ ∈ restricted t.station t.nil s, (1 : ℤ) := by
        refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => ?_)
        rw [branch, abs_mul]
        exact mul_le_one₀ (t.factor_small hs ..) (abs_nonneg _)
          ((show ∀ s : SignType, |(s : ℤ)| ≤ 1 by intro s; cases s <;> decide) _)
      _ ≤ ∑ _ : t.Alpha, (1 : ℤ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by norm_num)
      _ = _ := by rw [sum_const, t.card_alpha]; simp
  loc {s e e' x x' y y'} he hx hy := by
    dsimp only [Panel.sheet, panel]
    refine sum_congr rfl fun a _ => ?_
    unfold branch
    rw [t.factor_congr s he (fun _ _ => rfl)]
    rw [h.locality s z hz _ _ _ _ (t.pins_congr s hx (fun _ _ => rfl))
      (pickup_congr z s hy)]

/-- Expand out that site's sum at every site (using locality): sheet value is a global sum
over `α`. -/
lemma panel_eval (z : Key g cap) (hz : F.valid z) (e x) :
    ((t.panel F).sheet z).eval e x =
      ∑ a : t.Alpha, t.eval e (t.digits a) * ∑ l : Stamp.Load z,
        ∏ s : g.S, (F.digit z (t.pins x a) l s : ℤ) := by
  unfold Sheet.eval
  dsimp only [Panel.sheet, panel, fee]
  rw [sum_words]
  simp_rw [mul_sum, pickup_both]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [product_sum_restricted]
  · simp_rw [branch, prod_mul_distrib, prod_factor]
  · intro s a a' ha
    unfold branch
    rw [t.factor_congr s (fun _ _ _ => rfl) ha]
    rw [h.locality s z hz _ _ _ _
      (t.pins_congr s (fun _ _ _ _ => rfl) ha)
      (fun _ _ _ => rfl)]

/-- Thus ticket contribution sums old tile (on `α`) times stamp ticket (one summand in stamp
representation of demand). -/
lemma cash_eq (z : Key g cap) (hz : F.valid z) (e x) :
    (t.panel F).cash e x z =
      ∑ a : t.Alpha, (t.eval e (t.digits a) : ℚ) * F.ticket z (t.pins x a) := by
  rw [Panel.cash, ite_eq_left (show (t.panel F).valid z from hz), t.panel_eval F h z hz]
  have cast (s : SignType) : ((s : ℤ) : ℚ) = (s : ℚ) := by cases s <;> simp
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, cast]
  rw [mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm ..

omit h [Fintype D] in
lemma sum_valid (v : Key g cap → ℚ) (hv : ∀ z, ¬ F.valid z → v z = 0) :
    ∑ z, v z = ∑ z : F.Choice, v z.val := by
  let s : Finset (Key g cap) := {z | F.valid z}
  rw [← sum_subtype s (by simp [s])]
  symm
  exact sum_subset (subset_univ _) fun z _ hn => hv z (by simpa [s] using hn)

/-- Recovering the tile by demand equality, and obtaining balance by charging extra risk for
summing `α` (old tile is ternary). -/
lemma panel_good (hs : t.Small) : (t.panel F).Good N L H B t where
  fair z hz := {
    width := by
      have e := h.widths z hz
      rw [t.mass_order] at e
      exact e
    cost x hx := by
      have e := h.price z hz x (t.quote hx)
      rw [t.mass_order] at e
      dsimp only [fee]
      push_cast
      exact e }
  ok := t.panel_ok F h hs
  total e x hx := by
    rw [t.sum_valid F]
    · simp_rw [fun z : F.Choice => t.cash_eq F h z.val z.property e x]
      rw [sum_comm]
      simp_rw [← mul_sum, h.total, t.ask]
      simp [t.recovery hx]
    · intro z hz; exact ite_eq_right hz
  balance e x := by
    have each (a : t.Alpha) := (h.balance (t.pins x a)).scalar
      (n := 0) (x := (t.eval e (t.digits a) : ℚ))
      (by rw [pow_zero]; exact_mod_cast t.eval_small hs ..)
      (by simp only [mul_zero, Nat.cast_zero, neg_zero]; exact EntV3.int _)
    refine (BalanceV3.sum each ?_).transfer ?_
    · rw [t.mass_order, Nat.card_eq_fintype_card, ← card_univ, t.card_alpha,
        Nat.clog_pow 2 _ (by decide : 1 < 2), zero_add, add_mul, one_mul]
      omega
    · intro v
      rw [t.sum_valid F]
      · exact sum_congr rfl fun z _ => congrArg (· * _) (t.cash_eq F h _ z.property e x)
      · intro z hz
        rw [Panel.cash, ite_eq_right (show ¬(t.panel F).valid z from hz), zero_mul]

end Tile

/-- Local rule for producing panels. -/
abbrev Seller (g : Shape) (k : ℕ) (D J : Type) (cap : ℕ) :=
  Tile g k D J → Panel g k D J cap

/-- Seller specification when ternary and capacity sufficient. -/
def Honest {g : Shape} {k : ℕ} {D J : Type} [Fintype D]
    {cap : ℕ} (N L H B : ℕ) (s : Seller g k D J cap) : Prop :=
  ∀ t, t.Small → N * mass t.req ≤ cap → B * mass t.req ≤ cap →
    (s t).Good N L H B t

lemma seller {g : Shape} {k : ℕ} {D : Type} [Fintype D] {N L H B : ℕ}
    (o : Stamp.Offers g.market.listing (Demand k D) N L H B) (J : Type) (cap : ℕ) :
    ∃ s : Seller g k D J cap, Honest N L H B s := by
  have each (t : Tile g k D J) : ∃ p : Panel g k D J cap, t.Small →
      N * mass t.req ≤ cap → B * mass t.req ≤ cap → p.Good N L H B t := by
    by_cases h : (N * mass t.req ≤ cap ∧ B * mass t.req ≤ cap)
    · obtain ⟨F, hF⟩ := o t.order cap cap
        (by rw [t.mass_order]; exact h.1)
        (by rw [t.mass_order]; exact h.2)
      exact ⟨t.panel F, fun hs _ _ => t.panel_good F hF hs⟩
    · exact ⟨⟨fun _ => False, fun _ _ _ _ _ => 0⟩, fun _ a b => (h ⟨a, b⟩).elim⟩
  exact Classical.skolem.mp each

end OfferSec


end Conjectures.Bsd.UpperSsFlatsBarrierV3.Press
