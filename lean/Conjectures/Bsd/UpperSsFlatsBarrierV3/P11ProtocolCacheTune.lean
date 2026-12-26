import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M09DeployScanScriptBlocks
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Balance
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P06DigitLineBlockSeedBusesFormat
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P08DesignFileStartCompSurvey

/-!
`Press` Wave 5: `Protocol`, `Cache`, `Tune`.
Verbatim port with Apache-2.0 attribution from `openai/math` at commit
`25d68c071b4859f800ddbe07a3d51f37830104d2`:
`OAI/NumberTheory/HeckeWeil/Flats/Press/{Protocol,Cache,Tune}.lean`.
-/

noncomputable section

open Finset
open Conjectures.Bsd.ShaFlatsIndstepV1 hiding shield_eq width_unit width_bool width_prop width_fin width_prod width_pi width_fun width_subtype
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1 (EucFlatOAI)
open Conjectures.Bsd.FlatsIndstepDeployApiV1

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3.Press

open scoped Circuit Classical

/-! ## 1. Protocol (`Press/Protocol.lean`) -/

section ProtocolSec

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Stamp capacity and digit count. -/
def cap (c : Scale) := c.p ^ shield 2040

/-- Precision for cut, budgeting for incoming exponent. -/
def goal (c : Scale) (limit : ℕ) := aim c + (aim c + limit)

/-- Ticket type for a box. -/
abbrev Ticket := Key t.g (cap c)

/-- Digit plane index. -/
abbrev Digit (c : Scale) := Fin (cap c)

/-- Ticket vector. -/
abbrev Tickets := t.Box → t.Ticket

/-- Digit plane per cell. -/
abbrev Digits := t.Cell → Digit c

/-- Assumptions sufficient for one layer: honest stamp with cut parameters, sound geometry
with potential limit `limit` before and `next` after, accepting counter budget `budget`
per counter type. -/
structure Protocol where
  before : Weight
  after : Weight
  limit : ℕ
  next : ℕ
  budget : ℕ
  N : ℕ
  L : ℕ
  H : ℕ
  tax : ℕ
  seller : Seller t.g t.k f.D f.J (cap c)
  honest : Honest N L H tax seller
  modest : N ≤ t.τ
  small : tax ≤ c.p
  bar : limit ≤ c.E * c.p
  cheap : budget ≤ c.E * c.p
  low : goal c limit + risk N limit ≤ L * (budget + 1)
  high : goal c limit + L * risk N limit ≤ H * (budget + 1)
  valid (r : Fabric f.D f.B t.Z) :
    r.Good → (t.stencil.pattern r).Valid r.graph
  bound (r : Fabric f.D f.B t.Z) (fees : t.Box → Fee t.g)
    (r' : Fabric t.D t.Cells t.Y) : r.Good → r.Mixed → r.potential before ≤ limit →
    let p := t.stencil.pattern r
    (∀ b, Fair N tax (p.layout b.1) (p.ask r b) (fees b)) →
    (∑ b, (fees b).counter) ≤ 2 * budget →
    p.Outcome r fees r' → r'.potential after ≤ next

variable {t : Turn f}

/-- Valid input point. -/
structure Point (P : t.Protocol) (s : Stock f) where
  a : Header f
  b : f.File
  ok : s.Valid P.before P.limit a b

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s)

/-- Input fabric. -/
def r := (s.row x.a x.b).web

/-- Intended survey lap statistics. -/
def tell (z : f.B × t.Y) := t.record fun i k => x.r.w (z.1, (t.mix i).get (z.2, k))

/-- Canonical survey report. -/
def summary := fill c x.tell

/-- Chosen mixer. -/
def i := t.vote x.summary

/-- Packed row. -/
def row : t.Packed := (s.row x.a x.b).pack (t.mix x.i).get

/-- Intended pattern from survey. -/
def net := t.pattern x.a x.summary

/-- Survey sums fit. -/
lemma summary_eq (b d) :
    (x.summary b d).val = ∑ y, x.tell (b, y) d := by
  apply fill_eq
  have hp100 := p_ge_100 c
  have hY : Fintype.card t.Y ≤ c.H := by
    change Fintype.card (Vec t.h × Vec (lo c)) ≤ c.H
    rw [Fintype.card_prod, card_vec, card_vec, ← pow_add, c.H_eq]
    apply Nat.pow_le_pow_right (by decide)
    have h1 := t.high.trans f.high
    have h2 := hi_add_lo_add_block c
    omega
  have hloadCap : f.loadCap ≤ c.p ^ 2002 := by
    unfold Format.loadCap; rw [shield_eq]
    calc f.progress * c.p ^ 2001 ≤ c.p * c.p ^ 2001 := Nat.mul_le_mul_right _ f.early
      _ = c.p ^ 2002 := by ring
  have hpowH (m : ℕ) (hm : m ≤ 5000) : c.p ^ m < c.H ^ 7 := by
    rw [c.p_eq, c.H_eq, ← pow_mul, ← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    obtain ⟨_, _, _, _, _, _, _, aj, aH, _, _⟩ := c.levels
    nlinarith
  have h (z : f.B × f.X) (p : Port f.D) : x.r.w z p ≤ f.loadCap :=
    (x.r.load_one z p).trans (x.ok.load z)
  have g (j : t.Index) (y : t.Y) :=
    score_bound (fun k => x.r.w (b, (t.mix j).get (y, k))) f.loadCap (fun _ => x.ok.load _)
  have h2k : 2 ^ t.k ≤ c.p := t.pack.trans t.tau_le_p
  cases d with
  | inl d =>
    have hstep (y : t.Y) : x.tell (b, y) (.inl d) ≤ c.p ^ 2003 := by
      simp only [tell, record]
      calc (∑ k : Vec t.k, x.r.w (b, (t.mix 0).get (y, k)) d)
          ≤ ∑ _k : Vec t.k, f.loadCap := sum_le_sum fun k _ => h _ _
        _ = 2 ^ t.k * f.loadCap := by rw [sum_const, card_univ, card_vec, smul_eq_mul]
        _ ≤ c.p * c.p ^ 2002 := Nat.mul_le_mul h2k hloadCap
        _ = c.p ^ 2003 := by ring
    calc (∑ y : t.Y, x.tell (b, y) (.inl d))
        ≤ ∑ _y : t.Y, c.p ^ 2003 := sum_le_sum fun y _ => hstep y
      _ = Fintype.card t.Y * c.p ^ 2003 := by rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ c.H * c.p ^ 2003 := Nat.mul_le_mul_right _ hY
      _ < c.H * c.H ^ 7 := Nat.mul_lt_mul_of_pos_left (hpowH 2003 (by decide)) (ScaleAux.H_pos c)
      _ = rad c := by unfold rad; ring
  | inr j =>
    have hstep (y : t.Y) : x.tell (b, y) (.inr j) ≤ c.p ^ 4010 := by
      simp only [tell, record]
      refine (g j y).trans ?_
      have hopt : Fintype.card (Option (Port f.D)) ≤ 3 * c.p := by
        rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, ← Nat.card_eq_fintype_card]
        have := f.dirs.trans (M_le_p c); omega
      have hk1 : t.k + 1 ≤ 2 * c.p := by
        have := t.k_le.trans t.tau_le_p; omega
      have hsq : (2 ^ t.k * f.loadCap) ^ 2 ≤ c.p ^ 4006 := by
        calc (2 ^ t.k * f.loadCap) ^ 2
            ≤ (c.p * c.p ^ 2002) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul h2k hloadCap) 2
          _ = c.p ^ 4006 := by ring
      calc Fintype.card (Option (Port f.D)) * ((t.k + 1) * (2 ^ t.k * (2 ^ t.k * f.loadCap) ^ 2))
          ≤ (3 * c.p) * ((2 * c.p) * (c.p * c.p ^ 4006)) := by gcongr
        _ = 6 * c.p ^ 4009 := by ring
        _ ≤ c.p ^ 4010 := mul_p_pow_le c (by omega) (by decide)
    calc (∑ y : t.Y, x.tell (b, y) (.inr j))
        ≤ ∑ _y : t.Y, c.p ^ 4010 := sum_le_sum fun y _ => hstep y
      _ = Fintype.card t.Y * c.p ^ 4010 := by rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ c.H * c.p ^ 4010 := Nat.mul_le_mul_right _ hY
      _ < c.H * c.H ^ 7 := Nat.mul_lt_mul_of_pos_left (hpowH 4010 (by decide)) (ScaleAux.H_pos c)
      _ = rad c := by unfold rad; ring

/-- Jobs verify exactly this report (given the file is read on this scratch). -/
lemma verified (v : t.Surveyor) (d e u)
    (need : v.Need (t.census s) d) (see : x.b = s.tape.get u)
    (z : t.Summary) :
    verdict d e u (t.survey s v z) = yes (z = x.summary) := by
  rw [survey, need.eval _ _ _ _ _ (fun b y => (True, x.tell (b, y)))]
  · rw [claims_iff _ x.summary x.summary_eq]
    simp
  · intros
    unfold census tell r
    rw [see]
    rfl

lemma web : x.row.web = x.r.pack (t.mix x.i).get := rfl

lemma good : x.row.web.Good := x.r.good_pack (t.mix x.i).get x.ok.good

lemma small : x.row.Small := fun z => x.ok.small (sendPos (t.mix x.i).get z)

lemma load (z) : x.row.web.load z ≤ f.loadCap := x.ok.load (sendPos (t.mix x.i).get z)

lemma W : x.row.web.W ≤ P.limit := by rw [x.web, Fabric.W_pack]; exact x.ok.W

lemma safe : x.row.web.potential P.before ≤ P.limit := by
  rw [x.web, Fabric.potential_pack]; exact x.ok.safe

/-- Chosen mixer works since survey truly measures bank scores. -/
lemma mixed : x.row.web.Mixed := by
  rw [x.web]
  apply x.r.mixed_pack _ t.eqn
  intro j
  have e (k : t.Index) : roll x.summary (.inr k) = ∑ b, x.r.bank (t.mix k) b :=
    sum_congr rfl fun b _ => x.summary_eq b (.inr k)
  have := t.wins_vote x.summary j
  rw [e, e] at this
  exact this

/-- Pattern matches stencil strategy (survey also has correct totals). -/
lemma net_eq : x.net = t.stencil.pattern x.row.web := by
  refine t.design_eq x.row.web (t.totals x.summary) ?_ x.load
  intro b d
  rw [totals, x.summary_eq, x.web, Fabric.total_pack,
    ← x.r.total_pack (t.mix 0).get, Fabric.total]
  symm
  rw [Fintype.sum_prod_type]
  rfl

lemma valid : x.net.Valid x.row.graph := by rw [x.net_eq]; exact P.valid x.row.web x.good

/-- Intended transaction. -/
def auction : Auction t.g t.k f.D t.D f.B t.Y f.J (cap c) :=
  ⟨x.row, x.net, P.seller, x.good, x.valid⟩

/-- Ticket validity and cut. -/
def wins (z : t.Tickets) : Prop := x.auction.Wins P.budget z

/-- Intended exchange given tickets. -/
def swap (z : t.Tickets) := x.auction.exchange z

/-- Selected mode. -/
def mode (z) := (x.swap z).mode

lemma mass_le (b) : mass (x.net.ask x.row.web b) ≤ t.τ * f.loadCap := by
  calc
    _ ≤ ∑ _ : Vec t.k, f.loadCap := sum_le_sum fun k _ =>
      le_trans (sum_le_sum fun d _ => by
        unfold Pattern.ask
        split
        · exact le_rfl
        · exact Nat.zero_le _) (x.load (b.1.1, b.2, k))
    _ = 2 ^ t.k * f.loadCap := by rw [sum_const, card_univ, card_vec, smul_eq_mul]
    _ ≤ t.τ * f.loadCap := Nat.mul_le_mul_right _ t.pack

/-- Stamp capacity suffices. -/
lemma backed : x.auction.Backed P.N P.L P.H P.tax := by
  have hloadCap : f.loadCap ≤ c.p ^ 2002 := by
    unfold Format.loadCap; rw [shield_eq]
    calc f.progress * c.p ^ 2001 ≤ c.p * c.p ^ 2001 := Nat.mul_le_mul_right _ f.early
      _ = c.p ^ 2002 := by ring
  have hmass : ∀ b, mass (x.net.ask x.row.web b) ≤ c.p ^ 2003 := fun b =>
    (x.mass_le b).trans (by
      calc t.τ * f.loadCap ≤ c.p * c.p ^ 2002 := Nat.mul_le_mul t.tau_le_p hloadCap
        _ = c.p ^ 2003 := by ring)
  apply x.auction.backed P.honest x.small
  · intro b
    change P.N * mass (x.net.ask x.row.web b) ≤ cap c
    unfold cap; rw [shield_eq]
    calc P.N * mass (x.net.ask x.row.web b)
        ≤ c.p * c.p ^ 2003 := Nat.mul_le_mul (P.modest.trans t.tau_le_p) (hmass b)
      _ = c.p ^ 2004 := by ring
      _ ≤ c.p ^ 2040 := p_pow_le_p_pow c (by decide)
  · intro b
    change P.tax * mass (x.net.ask x.row.web b) ≤ cap c
    unfold cap; rw [shield_eq]
    calc P.tax * mass (x.net.ask x.row.web b)
        ≤ c.p * c.p ^ 2003 := Nat.mul_le_mul P.small (hmass b)
      _ = c.p ^ 2004 := by ring
      _ ≤ c.p ^ 2040 := p_pow_le_p_pow c (by decide)

lemma fair (z) (hz : x.auction.accepts z) (b) :
    Fair P.N P.tax (x.net.layout b.1) (x.net.ask x.row.web b) ((x.swap z).fee b) :=
  (x.backed b).fair (z b) (hz b)

/-- Cell pile bound maintains load cap and suffices for digit expansion. -/
lemma pile (z) (hz : x.auction.accepts z) (w) :
    ((x.swap z).batch w).pile ≤ t.next.loadCap := by
  have hτ : 1000000 ≤ t.τ := by have := t.ample; rwa [shield_eq] at this
  have h (b : t.Box) :
      x.net.pile x.row.web (x.swap z).fee b ≤ 4 * t.τ ^ 2 * f.loadCap := by
    unfold Pattern.pile
    have hw := (x.fair z hz b).width
    have hm := x.mass_le b
    have hN := P.modest
    calc mass (x.net.ask x.row.web b) + 2 * ∑ a, ((x.swap z).fee b).width a
        ≤ mass (x.net.ask x.row.web b) + 2 * (P.N * mass (x.net.ask x.row.web b)) := by gcongr
      _ = (1 + 2 * P.N) * mass (x.net.ask x.row.web b) := by ring
      _ ≤ (1 + 2 * t.τ) * (t.τ * f.loadCap) := by gcongr
      _ ≤ (4 * t.τ) * (t.τ * f.loadCap) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * t.τ ^ 2 * f.loadCap := by ring
  change (∑ a : t.g.C, x.net.pile x.row.web (x.swap z).fee
      ((x.swap z).plan.pullNode (w, a)).1) ≤ _
  rw [Format.loadCap, t.progress_next]
  have hC : Fintype.card t.g.C.ty ≤ t.τ := by rw [← Nat.card_eq_fintype_card]; exact t.seats
  have h4 : 4 * t.τ ^ 3 ≤ t.τ ^ shield 100 := by
    rw [shield_eq]
    calc 4 * t.τ ^ 3 ≤ t.τ * t.τ ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = t.τ ^ 4 := by ring
      _ ≤ t.τ ^ 100 := Nat.pow_le_pow_right (by omega) (by decide)
  calc (∑ a : t.g.C, x.net.pile x.row.web (x.swap z).fee
        ((x.swap z).plan.pullNode (w, a)).1)
      ≤ ∑ _a : t.g.C, 4 * t.τ ^ 2 * f.loadCap := sum_le_sum fun a _ => h _
    _ = Fintype.card t.g.C.ty * (4 * t.τ ^ 2 * f.loadCap) := by rw [sum_const, card_univ, smul_eq_mul]
    _ ≤ t.τ * (4 * t.τ ^ 2 * f.loadCap) := Nat.mul_le_mul_right _ hC
    _ = (4 * t.τ ^ 3) * (f.progress * c.p ^ shield 2001) := by unfold Format.loadCap; ring
    _ ≤ t.τ ^ shield 100 * (f.progress * c.p ^ shield 2001) := Nat.mul_le_mul_right _ h4
    _ = t.τ ^ shield 100 * f.progress * c.p ^ shield 2001 := by ring

lemma digits (z) (hz : x.auction.accepts z) (w) :
    ((x.swap z).batch w).pile * 2 < cap c := by
  have hp100 := p_ge_100 c
  refine (Nat.mul_le_mul_right 2 (x.pile z hz w)).trans_lt ?_
  unfold Format.loadCap cap
  rw [shield_eq, shield_eq]
  have h1 : t.next.progress * c.p ^ 2001 * 2 ≤ 2 * c.p ^ 2002 := by
    calc t.next.progress * c.p ^ 2001 * 2
        ≤ c.p * c.p ^ 2001 * 2 := by gcongr; exact t.next.early
      _ = 2 * c.p ^ 2002 := by ring
  have h2 : 2 * c.p ^ 2002 < c.p ^ 2003 := by
    conv_rhs => rw [show (2003 : ℕ) = 2002 + 1 by rfl, pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (ScaleAux.p_pos c) 2002)
  exact (h1.trans_lt h2).trans_le (p_pow_le_p_pow c (by decide))

lemma load_next (z) (hz : x.auction.accepts z) (w) :
    (x.swap z).raw.web.load w ≤ t.next.loadCap :=
  ((x.swap z).outcome.load w).trans (x.pile z hz w)

/-- Thus potential maintained on winning branches. -/
lemma safe_next (z) (hz : x.wins z) :
    (x.swap z).raw.web.potential P.after ≤ P.next := by
  have h := P.bound x.row.web (x.swap z).fee (x.swap z).raw.web x.good x.mixed x.safe
  rw [← x.net_eq] at h
  refine h (x.fair z hz.1) ?_ (x.swap z).outcome
  change (∑ b, ((z b).lo.val + (z b).hi.val)) ≤ _
  rw [sum_add_distrib, two_mul]
  exact Nat.add_le_add hz.2.1 hz.2.2

end Point

/-- Window to keep term for expansion (else `Stock.Valid.far`). -/
def Protocol.window (P : t.Protocol) (a : Header f) : Prop :=
  a.exponent.val.natAbs ≤ aim c + P.limit

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s)

/-- New exponent. -/
def shift (z : t.Tickets) (j : t.Digits) : ℤ :=
  x.a.exponent.val + (Auction.change z + ↑(∑ w, (j w).val))

/-- Old socket data reordered. -/
def ext (e : c.Exterior) := x.a.lines.ext (air e) ∘ sendPos (t.mix x.i).get

/-- Intended new term. -/
def term (e : c.Exterior) (z : t.Tickets) (j : t.Digits) : ℚ :=
  2 ^ x.shift z j *
    (((x.swap z).raw.digit j).eval ((x.swap z).nextExt (x.ext e)) : ℚ)

/-- Intended expansion within window (implemented in `Branch`). -/
lemma near (e : c.Exterior) (hw : P.window x.a) :
    NearV3 (aim c) (s.value x.a x.b e) (∑ z, ∑ j, if x.wins z then x.term e z j else 0) := by
  have risk_le : risk P.N x.auction.row.web.W ≤ risk P.N P.limit := by
    unfold risk; gcongr <;> exact x.W
  have h := (x.auction.cut x.backed (x.ext e) P.budget (goal c P.limit) x.digits
    (le_trans (Nat.add_le_add le_rfl risk_le) P.low)
    (le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ risk_le)) P.high)).shift
    x.a.exponent.val (show aim c + _ ≤ _ from Nat.add_le_add (Nat.le_refl (aim c))
      (show _ ≤ aim c + P.limit from hw))
  have eq : x.auction.row.eval (x.ext e) = (s.row x.a x.b).eval (x.a.lines.ext (air e)) :=
    (s.row x.a x.b).eval_pack (t.mix x.i).get (x.a.lines.ext (air e))
  rw [eq, mul_sum] at h
  refine Eq.mp (congrArg (NearV3 _ _) (sum_congr (congrArg _ (Subsingleton.elim _ _)) ?_)) h
  intro z _
  unfold wins
  split
  next hz =>
    rw [mul_sum]
    refine sum_congr (congrArg _ (Subsingleton.elim _ _)) fun j _ => ?_
    symm
    rw [term, shift, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), mul_assoc]
    rfl
  next hz => simp

end Point

end Turn

end ProtocolSec

/-! ## 2. Cache (`Press/Cache.lean`) -/

section CacheSec

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Local pattern info for a box. -/
abbrev Map := Layout t.g t.k f.D × (Bool → Routes t.g t.k f.D t.D)

/-- Pre-transaction data at a box. -/
abbrev Pack := t.Map × (Vec t.k → f.Code)

/-- Box data: local pattern info, old gate codes for whole pack, ticket. -/
abbrev Cache := t.Pack × t.Ticket

/-- Data gathered at a cell: mode and pulled site-box data. -/
abbrev Tray := Bool × (t.g.C → t.g.S × t.Cache)

/-- Cell description adding digit. -/
abbrev Payload := t.Tray × Digit c

/-- Box data from pattern, by box base. -/
def map (p : t.Pat) (b : t.Boxes) : t.Map :=
  (p.layout b, fun m => (p.plan m).routes b)

/-- Collect site-box data. -/
def tray (p : t.Pat) (m : Bool) (data : t.Box → t.Cache) (w : t.Cell) : t.Tray :=
  (m, fun a =>
    let r := (p.plan m).pullNode (w, a)
    (r.2, data r.1))

variable {t : Turn f}

/-- Local tile decoding. -/
def tile (s : Stock f) (v : t.Pack) : Tile t.g t.k f.D f.J :=
  ⟨v.1.1, s.decode ∘ v.2⟩

/-- Local node decoding. -/
def node (P : t.Protocol) (s : Stock f) (m : Bool) (v : t.g.S × t.Cache) :
    Node t.g t.k f.D t.D f.J :=
  let a := tile s v.2.1
  ⟨a, (P.seller a).sheet v.2.2, v.2.1.1.2 m, v.1⟩

/-- Local decoding of next gate from cell description. -/
def gate (P : t.Protocol) (s : Stock f) (v : t.Payload) : Gate t.D t.Slots :=
  let b : Batch t.g t.k f.D t.D f.J := ⟨node P s v.1.1 ∘ v.1.2⟩
  b.gate.digit v.2

/-- File allocation and codec. -/
structure Memory (P : t.Protocol) (s : Stock f) where
  n : ℕ
  room : n + 3 ≤ c.p
  box : Placement c t.Boxes
  box_at : box.start = floorAt c n
  cell : Stock t.next
  cell_at : cell.p.start = floorAt c (n + 1)
  save : t.Cache ↪ Word c
  write : t.Payload ↪ Word c
  law (v) : cell.gate (write v) = gate P s v

lemma width_cache_le (t : Turn f) :
    width t.Cache ≤ 2 * t.τ ^ 2 * f.progress * c.p ^ 20 := by
  have hp100 := p_ge_100 c
  have hτ : 1000000 ≤ t.τ := by have := t.ample; rwa [shield_eq] at this
  have hτp : t.τ ≤ c.p := t.tau_le_p
  have hS : Nat.card t.g.S.ty ≤ t.τ := t.sites
  have hA : Nat.card t.g.A.ty ≤ t.τ := t.edges
  have hT : Nat.card t.g.T.ty ≤ t.τ := t.labels
  have hVk : Nat.card (Vec t.k) ≤ t.τ := by rw [card_vector]; exact t.pack
  have hD : Nat.card (Port f.D) ≤ 2 * c.p := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    have := f.dirs.trans (M_le_p c); omega
  have hBool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have wS : width t.g.S.ty ≤ t.τ := by
    rw [Circuit.width_alpha]; exact (clog_two_le_self _).trans hS
  have wT : width t.g.T.ty ≤ t.τ := by
    rw [Circuit.width_alpha]; exact (clog_two_le_self _).trans hT
  have wD' : width t.D.ty ≤ c.p := by
    rw [Circuit.width_alpha]; exact (clog_two_le_self _).trans (t.dirs.trans (M_le_p c))
  have wTrace : width (Trace t.g t.D) ≤ 3 * c.p := by
    change width (Option t.D.ty × t.g.T.ty) ≤ _
    rw [width_prod, width_option]; omega
  have wLayout : width (Layout t.g t.k f.D) ≤ 4 * t.τ ^ 2 * c.p := by
    change width ((Vec t.k → Bool) × (Vec t.k → t.g.S) × (Vec t.k → Port f.D → t.g.S)) ≤ _
    rw [width_prod, width_prod, width_fun, width_fun, width_fun, width_fun, width_bool]
    have hτ2 : t.τ ≤ t.τ ^ 2 := by nlinarith only [hτ]
    have h1 : Nat.card (Vec t.k) * 1 ≤ t.τ ^ 2 * c.p := by nlinarith only [hVk, hτ2, hp100]
    have h2 : Nat.card (Vec t.k) * width t.g.S.ty ≤ t.τ ^ 2 * c.p := by
      have h' : Nat.card (Vec t.k) * width t.g.S.ty ≤ t.τ * t.τ := Nat.mul_le_mul hVk wS
      rw [← sq] at h'
      nlinarith only [h', hp100]
    have h3 : Nat.card (Vec t.k) * (Nat.card (Port f.D) * width t.g.S.ty) ≤ 2 * t.τ ^ 2 * c.p := by
      calc Nat.card (Vec t.k) * (Nat.card (Port f.D) * width t.g.S.ty)
          ≤ t.τ * ((2 * c.p) * t.τ) := Nat.mul_le_mul hVk (Nat.mul_le_mul hD wS)
        _ = 2 * t.τ ^ 2 * c.p := by ring
    linarith only [h1, h2, h3]
  have wRoutes : width (Routes t.g t.k f.D t.D) ≤ 9 * t.τ * c.p ^ 2 := by
    change width ((Vec t.k → Port f.D → Trace t.g t.D) × (t.g.A → Trace t.g t.D)) ≤ _
    rw [width_prod, width_fun, width_fun, width_fun]
    have h1 : Nat.card (Vec t.k) * (Nat.card (Port f.D) * width (Trace t.g t.D)) ≤
        6 * t.τ * c.p ^ 2 := by
      calc Nat.card (Vec t.k) * (Nat.card (Port f.D) * width (Trace t.g t.D))
          ≤ t.τ * ((2 * c.p) * (3 * c.p)) := Nat.mul_le_mul hVk (Nat.mul_le_mul hD wTrace)
        _ = 6 * t.τ * c.p ^ 2 := by ring
    have h2 : Nat.card t.g.A.ty * width (Trace t.g t.D) ≤ 3 * t.τ * c.p ^ 2 := by
      have hcp2 : c.p ≤ c.p ^ 2 := by nlinarith only [hp100]
      calc Nat.card t.g.A.ty * width (Trace t.g t.D)
          ≤ t.τ * (3 * c.p) := Nat.mul_le_mul hA wTrace
        _ = 3 * t.τ * c.p := by ring
        _ ≤ 3 * t.τ * c.p ^ 2 := Nat.mul_le_mul_left _ hcp2
    linarith only [h1, h2]
  have wMap : width t.Map ≤ 22 * t.τ ^ 2 * c.p ^ 2 := by
    unfold Map
    rw [width_prod, width_fun, hBool]
    have hcp2 : c.p ≤ c.p ^ 2 := by nlinarith only [hp100]
    have hm1 : 4 * t.τ ^ 2 * c.p ≤ 4 * t.τ ^ 2 * c.p ^ 2 := Nat.mul_le_mul_left _ hcp2
    have hm2 : 2 * (9 * t.τ * c.p ^ 2) ≤ 18 * t.τ ^ 2 * c.p ^ 2 := by
      have hτ2 : t.τ ≤ t.τ ^ 2 := by nlinarith only [hτ]
      calc 2 * (9 * t.τ * c.p ^ 2) = 18 * t.τ * c.p ^ 2 := by ring
        _ ≤ 18 * t.τ ^ 2 * c.p ^ 2 := by gcongr
    linarith only [wLayout, wRoutes, hm1, hm2]
  have wCode : width (Vec t.k → f.Code) ≤ t.τ * f.progress * c.p ^ 20 := by
    rw [width_fun]
    change Nat.card (Vec t.k) * width (Bits f.codeBits) ≤ _
    rw [width_bits]; unfold Format.codeBits
    calc Nat.card (Vec t.k) * (f.progress * c.p ^ 20)
        ≤ t.τ * (f.progress * c.p ^ 20) := Nat.mul_le_mul_right _ hVk
      _ = t.τ * f.progress * c.p ^ 20 := by ring
  have hcap_clog : Nat.clog 2 (2 * cap c + 1) ≤ 2041 * c.p := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    unfold cap; rw [shield_eq]
    have h1 : 1 ≤ 2 ^ (c.dp * 2040) := Nat.one_le_pow _ _ (by decide)
    have hdp := dp_le_p c
    calc 2 * c.p ^ 2040 + 1
        = 2 * 2 ^ (c.dp * 2040) + 1 := by rw [c.p_eq, ← pow_mul]
      _ ≤ 2 ^ (c.dp * 2040 + 2) := by rw [pow_succ, pow_succ]; omega
      _ ≤ 2 ^ (2041 * c.p) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcap1_clog : Nat.clog 2 (cap c + 1) ≤ 2041 * c.p :=
    (Nat.clog_mono_right 2 (by omega : cap c + 1 ≤ 2 * cap c + 1)).trans hcap_clog
  have wTicket : width t.Ticket ≤ 4082 * t.τ * c.p := by
    unfold Ticket Key
    change width ((t.g.A → Fin (cap c + 1)) × Signed (cap c) × Fin (cap c + 1) × Fin (cap c + 1)) ≤ _
    rw [width_prod, width_prod, width_prod, width_fun, width_fin, SignedAux.width_eq]
    have h1 : Nat.card t.g.A.ty * Nat.clog 2 (cap c + 1) ≤ t.τ * (2041 * c.p) :=
      Nat.mul_le_mul hA hcap1_clog
    have h2 : 3 * (2041 * c.p) ≤ 2041 * t.τ * c.p := by nlinarith only [hτ, hp100]
    linarith only [h1, h2, hcap_clog, hcap1_clog]
  unfold Cache Pack
  rw [width_prod, width_prod]
  have hf1 : 1 ≤ f.progress := f.started
  have h22 : 22 * c.p ^ 2 ≤ c.p ^ 20 := mul_p_pow_le c (by omega) (by decide)
  have h4082 : 4082 * c.p ≤ c.p ^ 20 := by
    have : 4082 ≤ 2 ^ 12 := by decide
    have : 2 ^ 12 ≤ c.p := two_pow_le_p c (by decide)
    have h' : 4082 * c.p ^ 1 ≤ c.p ^ 20 := mul_p_pow_le c (by omega) (by decide)
    simpa [pow_one] using h'
  have h1 : width t.Map ≤ t.τ ^ 2 * f.progress * c.p ^ 20 := by
    calc width t.Map ≤ 22 * t.τ ^ 2 * c.p ^ 2 := wMap
      _ = t.τ ^ 2 * (22 * c.p ^ 2) := by ring
      _ ≤ t.τ ^ 2 * c.p ^ 20 := Nat.mul_le_mul_left _ h22
      _ = t.τ ^ 2 * 1 * c.p ^ 20 := by ring
      _ ≤ t.τ ^ 2 * f.progress * c.p ^ 20 := by gcongr
  have h2 : width t.Ticket ≤ t.τ * f.progress * c.p ^ 20 := by
    calc width t.Ticket ≤ 4082 * t.τ * c.p := wTicket
      _ = t.τ * (4082 * c.p) := by ring
      _ ≤ t.τ * c.p ^ 20 := Nat.mul_le_mul_left _ h4082
      _ = t.τ * 1 * c.p ^ 20 := by ring
      _ ≤ t.τ * f.progress * c.p ^ 20 := by gcongr
  have h3 : 2 * (t.τ * f.progress * c.p ^ 20) ≤ t.τ ^ 2 * f.progress * c.p ^ 20 := by
    have h2t : 2 * t.τ ≤ t.τ ^ 2 := by nlinarith only [hτ]
    calc 2 * (t.τ * f.progress * c.p ^ 20) = (2 * t.τ) * (f.progress * c.p ^ 20) := by ring
      _ ≤ t.τ ^ 2 * (f.progress * c.p ^ 20) := Nat.mul_le_mul_right _ h2t
      _ = t.τ ^ 2 * f.progress * c.p ^ 20 := by ring
  linarith only [h1, wCode, h2, h3]

/-- Can set this up: cell description fits increased gate-code budget. -/
lemma memory (P : t.Protocol) (s : Stock f) (n : ℕ) (room : n + 3 ≤ c.p) :
    ∃ m : Memory P s, m.n = n := by
  have hp100 := p_ge_100 c
  have hτ : 1000000 ≤ t.τ := by have := t.ample; rwa [shield_eq] at this
  have hBoxes : Nat.card t.Boxes ≤ c.E / c.H * c.p ^ 4 := by
    change Nat.card (f.B × t.g.R.ty) ≤ _
    rw [Nat.card_prod]
    calc Nat.card f.B * Nat.card t.g.R.ty
        ≤ (c.E / c.H * c.p ^ 2) * c.p := Nat.mul_le_mul f.card_B_le (t.copies.trans t.tau_le_p)
      _ = c.E / c.H * c.p ^ 3 := by ring
      _ ≤ c.E / c.H * c.p ^ 4 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  obtain ⟨b, hb⟩ := place (c := c) (B := t.Boxes) n (by omega) hBoxes
  have hCacheWord : width t.Cache ≤ word c := by
    unfold word; rw [shield_eq]
    calc width t.Cache ≤ 2 * t.τ ^ 2 * f.progress * c.p ^ 20 := width_cache_le t
      _ ≤ 2 * c.p ^ 2 * c.p * c.p ^ 20 := by
          gcongr
          · exact t.tau_le_p
          · exact f.early
      _ = 2 * c.p ^ 23 := by ring
      _ ≤ c.p ^ 128 := mul_p_pow_le c (by omega) (by decide)
  let _ : Finite (Layout t.g t.k f.D) :=
    Finite.of_injective (fun l : Layout t.g t.k f.D => (l.active, l.body, l.exit))
      fun a b h => by cases a; cases b; cases h; rfl
  let _ : Finite (Routes t.g t.k f.D t.D) :=
    Finite.of_injective (fun r : Routes t.g t.k f.D t.D => (r.old, r.supply))
      fun a b h => by cases a; cases b; cases h; rfl
  let _ : Finite t.Map := inferInstance
  let _ : Finite t.Pack := inferInstance
  let _ : Finite t.Ticket := inferInstance
  let _ : Finite t.Cache := inferInstance
  let _ : Finite t.Tray := inferInstance
  let _ : Finite t.Payload := inferInstance
  obtain ⟨save⟩ := file_encode (c := c) (A := t.Cache) (short_of_width _ _ hCacheWord)
  have short : width t.Payload ≤ t.next.codeBits := by
    conv_rhs => rw [Format.codeBits, t.progress_next]
    unfold Payload Tray Digit
    rw [width_prod, width_prod, width_bool, width_fun, width_prod, width_fin]
    have wS : width t.g.S.ty ≤ t.τ := by
      rw [Circuit.width_alpha]; exact (clog_two_le_self _).trans t.sites
    have hC : Nat.card t.g.C.ty ≤ t.τ := t.seats
    have hcap_clog : Nat.clog 2 (cap c) ≤ 2040 * c.p := by
      conv_lhs => unfold cap; rw [shield_eq, c.p_eq, ← pow_mul, Nat.clog_pow 2 _ (by decide : 1 < 2)]
      have := dp_le_p c; omega
    have hf1 : 1 ≤ f.progress := f.started
    have hwc := width_cache_le t
    have h1 : 1 + Nat.card t.g.C.ty * (width t.g.S.ty + width t.Cache) + Nat.clog 2 (cap c) ≤
        4 * t.τ ^ 3 * f.progress * c.p ^ 20 := by
      have hS_le : width t.g.S.ty ≤ t.τ ^ 2 * f.progress * c.p ^ 20 := by
        have h20 : 1 ≤ c.p ^ 20 := Nat.one_le_pow _ _ (ScaleAux.p_pos c)
        have hτ2 : t.τ ≤ t.τ ^ 2 := by nlinarith only [hτ]
        calc width t.g.S.ty ≤ t.τ := wS
          _ ≤ t.τ ^ 2 := hτ2
          _ = t.τ ^ 2 * 1 * 1 := by ring
          _ ≤ t.τ ^ 2 * f.progress * c.p ^ 20 := by gcongr
      have hmid : Nat.card t.g.C.ty * (width t.g.S.ty + width t.Cache) ≤
          3 * t.τ ^ 3 * f.progress * c.p ^ 20 := by
        calc Nat.card t.g.C.ty * (width t.g.S.ty + width t.Cache)
            ≤ t.τ * (3 * t.τ ^ 2 * f.progress * c.p ^ 20) :=
              Nat.mul_le_mul hC (by linarith only [hS_le, hwc])
          _ = 3 * t.τ ^ 3 * f.progress * c.p ^ 20 := by ring
      have htail : 1 + Nat.clog 2 (cap c) ≤ t.τ ^ 3 * f.progress * c.p ^ 20 := by
        have h2041 : 1 + 2040 * c.p ≤ c.p ^ 20 := by
          have : 2041 ≤ 2 ^ 11 := by decide
          have : 2 ^ 11 ≤ c.p := two_pow_le_p c (by decide)
          have h1' : 1 + 2040 * c.p ≤ 2041 * c.p := by omega
          have h2' : 2041 * c.p ^ 1 ≤ c.p ^ 20 := mul_p_pow_le c (by omega) (by decide)
          rw [pow_one] at h2'
          exact h1'.trans h2'
        have hτ3 : 1 ≤ t.τ ^ 3 * f.progress := Nat.mul_pos (pow_pos (by omega) 3) (by omega)
        calc 1 + Nat.clog 2 (cap c) ≤ 1 + 2040 * c.p := by omega
          _ ≤ c.p ^ 20 := h2041
          _ ≤ (t.τ ^ 3 * f.progress) * c.p ^ 20 := Nat.le_mul_of_pos_left _ hτ3
          _ = t.τ ^ 3 * f.progress * c.p ^ 20 := by ring
      linarith only [hmid, htail]
    have h4 : 4 * t.τ ^ 3 ≤ t.τ ^ shield 100 := by
      rw [shield_eq]
      calc 4 * t.τ ^ 3 ≤ t.τ * t.τ ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = t.τ ^ 4 := by ring
        _ ≤ t.τ ^ 100 := Nat.pow_le_pow_right (by omega) (by decide)
    calc 1 + Nat.card t.g.C.ty * (width t.g.S.ty + width t.Cache) + Nat.clog 2 (cap c)
        ≤ (4 * t.τ ^ 3) * (f.progress * c.p ^ 20) := by simpa [mul_assoc] using h1
      _ ≤ t.τ ^ shield 100 * (f.progress * c.p ^ 20) := Nat.mul_le_mul_right _ h4
      _ = t.τ ^ shield 100 * f.progress * c.p ^ 20 := by ring
  obtain ⟨cell, w, hc, law⟩ :=
    Stock.create t.next (n + 1) (by omega) (gate P s) (short_of_width _ _ short)
  exact ⟨⟨n, room, b, hb, cell, hc, save, w, law⟩, rfl⟩

variable (t : Turn f)

/-- Box private metadata. -/
abbrev BoxFile := t.Box → Word c

/-- Cell private metadata. -/
abbrev CellFile := t.Cell → Word c

/-- Private guesses for layer. -/
abbrev Secret := t.BoxFile × t.CellFile

namespace Memory

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (m : Memory P s)

/-- Lane allocation for both files. -/
def o : Offset c t.Y := m.cell.o

/-- Tape for box file. -/
def saved := m.box.tape m.o

lemma first : m.saved.Before (floorAt c (m.n + 1)) := by
  rw [floorAt, add_mul, one_mul, ← floorAt, ← m.box_at]
  exact m.box.before m.o

lemma second : m.cell.tape.After (floorAt c (m.n + 1)) := by
  rw [← m.cell_at]
  exact m.cell.p.after m.cell.o

/-- On scratch. -/
def tape : Tape c t.Secret :=
  m.saved.join m.cell.tape m.first m.second

lemma before : m.tape.Before (floorAt c (m.n + 3)) := by
  apply Tape.before_join
  · unfold floorAt; gcongr; omega
  · intro i
    apply (m.cell.p.before m.cell.o i).trans_le
    rw [m.cell_at]
    simp only [floorAt, add_mul]
    omega

lemma after : m.tape.After (floorAt c m.n) := by
  rintro (i | i)
  · rw [← m.box_at]; exact m.box.after m.o i
  · exact le_trans (by unfold floorAt; gcongr; omega) (m.second i)

/-- Read ticket field. -/
def ticket := field m.save ⟨fun _ => 0, default, 0, 0⟩

/-- Read digit field. -/
def digit := field m.write ⟨0, pow_pos (ScaleAux.p_pos c) _⟩

/-- Ticket vector from file. -/
def tickets (b : t.BoxFile) := m.ticket ∘ b

/-- Digit vector from file. -/
def digits (b : t.CellFile) := m.digit ∘ b

end Memory

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s) (m : Memory P s)

/-- Intended pre-transaction box data. -/
def pack (b : t.Box) : t.Pack :=
  (t.map x.net b.1, fun k => s.short (x.b (b.1.1, (t.mix x.i).get (b.2, k))))

/-- Intended cache given tickets. -/
def cache (z : t.Tickets) (b : t.Box) : t.Cache := (x.pack b, z b)

/-- Intended cell data before adding digit. -/
def tray (z : t.Tickets) := t.tray x.net (x.mode z) (x.cache z)

/-- Canonical box writing. -/
def boxes (z : t.Tickets) : t.BoxFile := m.save ∘ x.cache z

/-- Canonical cell writing. -/
def cells (z : t.Tickets) (j : t.Digits) : t.CellFile :=
  fun w => m.write (x.tray z w, j w)

lemma tickets (z) : m.tickets (x.boxes m z) = z := funext fun b =>
  field_write _ _ (x.pack b) (z b)

lemma digits_read (z j) : m.digits (x.cells m z j) = j := funext fun w =>
  field_write _ _ (x.tray z w) (j w)

/-- Decodes to intended gate. -/
lemma gate_next (z j w) :
    m.cell.gate (x.cells m z j w) = ((x.swap z).raw.digit j).gate w :=
  m.law (x.tray z w, j w)

end Point

end Turn

end CacheSec

/-! ## 3. Tune (`Press/Tune.lean`) -/

section TuneSec

namespace Tune

/-- Low cut parameter for stamps. -/
def low (r : ℕ) := r ^ shield 10000

/-- High cut parameter for stamps. -/
def high (r : ℕ) := r ^ shield 30000

variable {rates : Market → ℕ} {k : ℕ} {D D' : Alphabet} {a b : Weight} {r : ℝ}
  {m : Move k D D'}

/-- Structural complexity of one move. -/
def size (s : Sound rates a b r m) : ℕ :=
  let g := m.shape
  max (max (max (Nat.card g.S.ty) (Nat.card g.A.ty)) (max (Nat.card g.R.ty) (Nat.card g.L.ty)))
    (max (max (Nat.card g.C.ty) (Nat.card g.T.ty)) (max (rates g.market)
      (max s.bound.choose (max (Nat.card D'.ty)
        (max (Nat.card m.stencil.H.ty) (peak fun i => (m.stencil.path i).length))))))

variable (s : Strategy rates)

/-- Extract a uniform bound. -/
def complexity : ℕ :=
  max (peak fun i => size (s.sound i))
    (max (max (Nat.card (s.D 0).ty) (s.last + 1))
      (max (max ⌈(s.weight 0).a⌉₊ ⌈(s.weight 0).b⌉₊) (max (shield 1000000) (2 ^ s.k))))

/-- Stamps with tax in allowed bound. -/
def Fits (D D' : Alphabet) (rates : Market → ℕ) (r p : ℕ) (m : Move k D D') : Prop :=
  ∃ tax ≤ p, Stamp.Offers m.shape.market.listing (Demand k D) (rates m.shape.market)
    (low r) (high r) tax

/-- Parameters for an entire run. -/
structure Tuned (c : Scale) (τ : ℕ) : Prop where
  bounded : complexity s ≤ τ
  huge : τ ^ 8 ≤ c.M
  fits i : Fits _ _ rates c.r c.p (s.move i)

/-- Tuned strategy available at this scale. -/
def Armed (c : Scale) : Prop :=
  ∃ rates, ∃ s : Strategy rates, ∃ τ, Tuned s c τ

open Filter in
/-- Setting parameters in order under flat failure. -/
theorem armed [Technique] [Stamp.API] (k : ℕ) (fail : ¬ EucFlatOAI (k + 1)) :
    Scale.Large k Armed := by
  let r := fun m : Market => (Stamp.API.stamps m.listing).choose
  obtain ⟨s⟩ := Technique.exists_strategy (by omega) fail r
  unfold Scale.Large
  filter_upwards [eventually_ge_atTop (complexity s ^ 8)] with M hM
  refine Eventually.of_forall fun _ => Eventually.of_forall fun R => ?_
  have h (i) : ∃ tax, Stamp.Offers (s.move i).shape.market.listing (Demand s.k (s.D i))
      (r (s.move i).shape.market) (low (2 ^ R)) (high (2 ^ R)) tax := by
    obtain ⟨B, _, q⟩ := (Stamp.API.stamps (s.move i).shape.market.listing).choose_spec.2
      (Demand s.k (s.D i)) (low (2 ^ R)) (high (2 ^ R))
      (by unfold low; positivity) (by unfold high; positivity)
    exact ⟨B, q⟩
  choose B q using h
  filter_upwards [eventually_ge_atTop (peak B)] with d hd c _ e _ f g
  refine ⟨r, s, complexity s, le_rfl, e.symm ▸ hM, fun i => ⟨B i, ?_, ?_⟩⟩
  · refine (le_peak B i).trans (hd.trans ?_)
    rw [← g]
    have h1 : c.dS ≤ c.S := by have := ScaleAux.S_ge c; omega
    have h2 : c.S ≤ c.dp := by have := ScaleAux.dp_ge c; omega
    exact h1.trans (h2.trans (dp_le_p c))
  · rw [c.r_eq, f]; exact q i

end Tune

end TuneSec

end Conjectures.Bsd.UpperSsFlatsBarrierV3.Press
