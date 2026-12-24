import Conjectures.Bsd.ClosureExportRcBalletMega.M09AssemblyLayoutCost

/-!
Faithful zero-command interfaces for `Assembly.{Air,Airport,Bank,Cab,Championship,
Clutch,Coupon,Dance,Freight,Hoard,Invoice,Ledger,Sink,Stadium,Stamps,Stock,Tour,Tow,
Zeal,Zephyr}` and `Sharp.Protocols.{Cashbox,Sink}`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0);
OAI/NumberTheory/RankCircuits/Assembly/*.lean and Sharp/Protocols/{Cashbox,Sink}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RcBalletMega

open Filter Real
open NSA HX Square Ballet Window

namespace Assembly

def airspace (z : Archive) : Set Nat.Primes :=
  {p : Nat.Primes | p ∉ z.E.bad}

def AirBudget (z : Archive) : Prop :=
  Budgets (airspace z) z.E.θ z.E.flip z.rankR

def Allowed (z : Archive) (χ : Color) : Prop :=
  χ = clear ∨ χ = z.E.flip

def Light (x : HReal) : Prop :=
  (∀ n : ℕ, 0 < x n) ∧ Much (std 1) (hinv x) ∧ (QS 10000).Mod (hinv x)

def defaultSlot : Slot :=
  ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one⟩

/-- Cab carrier mirroring `Assembly.Cab`. -/
structure Cab (z : Archive) extends Freeze.Flare z where
  air : z.Air
  Y : Freeze.Dome z.E → VF.Output z
  dawn : ∀ p : Freeze.Dome z.E, VF.Dawn z (Y p)

namespace Cab

def ret {z : Archive} (F : Cab z) (p : Param) : VF.Output z :=
  F.Y ⟨fun _ => p.h, p.θ, p.c, True⟩

def lamp {z : Archive} (F : Cab z) (s : Slot) (p : Param) : (z.main.X s).Flag :=
  (F.ret p).Y s

def move {z : Archive} (F : Cab z) (s : Slot) (w : HReal) (p : Param) : (z.main.X s).Flag :=
  (z.main.X s).scaleFlag w ((z.main.X s).moveAut (F.torch.swing s) (F.lamp s p))

def dance {z : Archive} (F : Cab z) (G : Gear z.rankR) (d : Recipe) (q : Strip) (ε : HReal) :
    Play d q ε (z.main.X defaultSlot) :=
  { P := F.lamp defaultSlot (Param.y 0)
    y := ⟨F.lamp defaultSlot (Param.y 0), fun _ => F.lamp defaultSlot (Param.y 0)⟩
    x := ⟨F.lamp defaultSlot (Param.x z.rankR G.m 0), fun _ => F.lamp defaultSlot (Param.x z.rankR G.m 0)⟩
    M := fun _ => F.torch.swing defaultSlot
    vote := fun _ => F.lamp defaultSlot (Param.y 0) }

def PAS {z : Archive} (F : Cab z) : Prop :=
  ∀ s : Slot, s.Good z.main.G → ∀ p q : Param,
    AlmostLE (std 2) ((z.main.X s).nd (F.lamp s p) (F.lamp s q)).val (std (Param.ρ z.rankR p q))

def Lease {z : Archive} (F : Cab z) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ p : Param,
    AlmostLE (std 2) (VF.sectionCost z 1 ((F.ret p).K 1)) (std (K * (1 + p.h ^ 2 + p.v ^ 2)))

def Gauges {z : Archive} (F : Cab z) : Prop :=
  ∀ s : Slot, s.Good z.main.G → (∀ n : ℕ, 0 ≤ (z.main.X s).dim.val n) ∧ F.torch.calibrated

def Rent {z : Archive} (F : Cab z) (s : Slot) (N : z.main.G.R) (a : ℝ) : Prop :=
  ∀ p : Param, AlmostLE (std 2)
    (hdiv (z.main.curve.bundleD (z.main.slotBundle s 0)
      ((z.main.X s).cut (F.lamp s p) 0)).val N.val)
    (std (a * (1 + p.h ^ 2 + p.v ^ 2)))

def Coupon {z : Archive} (F : Cab z) (s : Slot) (N : z.main.G.R) (a : ℝ) (u : HReal) : Prop :=
  (∀ n : ℕ, 0 < u n) ∧ ∀ p : Param,
    AlmostLE (std 2)
      (hdiv (z.main.curve.bundleD (z.main.slotBundle s 0)
        ((z.main.X s).cut (F.move s (hmul (std p.θ) (hsqrt u)) p) 0)).val N.val)
      (std (a * (1 + p.h ^ 2 + p.v ^ 2) + Param.L z.rankR p))

def Coupons {z : Archive} (F : Cab z) : Prop :=
  (∀ s : Slot, s.Needle →
    F.Rent s (z.main.X s).volumeUnit 1 →
    F.Coupon s (z.main.X s).volumeUnit 1 (std s.a)) ∧
  (F.Rent defaultSlot (z.main.G.res (std 1)) 0 →
    F.Coupon defaultSlot (z.main.G.res (std 1)) 0 (std 1))

structure Lit {z : Archive} (F : Cab z) : Prop where
  pas : F.PAS
  lease : F.Lease
  gauges : F.Gauges
  coupons : F.Coupons

def Choreography {z : Archive} (F : Cab z) : Prop :=
  ∀ G : Gear z.rankR, ∃ K : ℝ, 1 ≤ K ∧ ∀ (d : Recipe) (q : Strip) (ε : HReal),
    (∀ n : ℕ, 0 < ε n) →
    (F.dance G d q ε).Quota (z.main.slotBundle defaultSlot 0) K

end Cab

/-- Ledger accounting structure mirroring `Assembly.Layout.Ledger` (normalized `wind = 1/2`). -/
structure Ledger {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Window.Tracks S θ) (χ : Window.Color) (K : ℝ)
    (scores : I × Bool → L.d.Reg → HReal) : Prop where
  net : ∀ i : I × Bool,
    Capped (hneg (fun n => ∑ j : L.d.Reg, scores i j n)) (K * (L.slot i).loss L.d)
  bank : ∀ i : I × Bool,
    Capped (hmul (std (L.slot i).buy) (scores i .none))
      (G.charge * (16 * L.d.fee) + K * ((L.slot i).blemish + (L.slot i).buy * (L.slot i).loss L.d)
        - L.d.edge G * StripProfile.mass (L.slot i))
  pay : ∀ j : L.d.RunIdx,
    Capped (fun n => ∑ i : I × Bool, (L.slot i).buy * scores i (.some j) n)
      ((G.charge * (1 + 30 / (L.d.N : ℝ)) +
        K * L.blemish / 4 +
        (L.cover + K * L.error θ - L.reward R χ)) / (2 * (L.d.N : ℝ)))
  fee_le_cost : ∀ i : I × Bool, L.d.fee ≤ (L.slot i).cost L.d
  blemish_le_cost : ∀ i : I × Bool, (L.slot i).blemish ≤ 64 * (L.slot i).cost L.d
  loss_le_cost : ∀ i : I × Bool, (L.slot i).buy * (L.slot i).loss L.d ≤ 64 * (L.slot i).cost L.d
  cost_nonneg : 0 ≤ L.cost
  mass_nonneg : 0 ≤ L.mass
  error_nonneg : 0 ≤ L.error θ

structure Compass {z : Archive} (F : Cab z) (ξ ε : HReal) where
  arc : Light ξ
  tangent : Light ε
  tracks : Window.Tracks (airspace z) z.E.θ
  sharp : ∀ p : Nat.Primes, p ∉ z.E.bad → Real.sin (z.E.θ p) ≠ 0

structure Clutch {z : Archive} (F : Cab z) (G : Gear z.rankR) (ε : HReal) (K : ℝ) : Prop where
  pace_pos : ∀ n : ℕ, 0 < ε n
  fuel_le : G.charge ≤ K
  big : 3200 ≤ K
  ledger_for : ∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {ξ : HReal} (M : Compass F ξ ε) (χ : Window.Color),
    L.Legal (airspace z) → Allowed z χ →
    ∃ scores : I × Bool → L.d.Reg → HReal,
      Ledger L G M.tracks χ K scores

/-- Conditional bridge for `Assembly.Account` mirroring `Cost.lean` & `Picture.lean` bounds. -/
class PictureAccountHyp : Prop where
  account_raw : ∀ {I : Type} [Fintype I] [DecidableEq I] {A : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    {r K D c : ℝ} {G : Gear r} {R : Window.Tracks A θ} {χ : Window.Color}
    (P : Picture I A),
    0 < r → Scenario G K P.S P.d P.U D c → P.M = SceneTarget P.S P.d →
    P.e.Accurate P.d θ P.S.X P.U → 1 ≤ K →
    (P.d.rank = true → χ = Window.clear) →
    (∑ i : I, ∑ j : I,
      if i = j then 0
      else R.stripMass ⟨2, Nat.prime_two⟩ (Set.Icc (P.C i).x (P.C j).x)) +
      Window.width ^ 2 * c * P.M ^ 2 ≤ P.S.X / 100 * P.reserve

/-- Conditional bridge for `Assembly.Deliver` mirroring `LayoutBound` realization. -/
class DeliverHyp : Prop where
  layout_deliver : ∀ {A : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Window.Color}
    {r : ℝ}, Budgets A θ χ r → 0 < r →
    ∀ rt : ℕ, (rt = 0 ∨ (rt ≤ r ∧ χ = Window.clear)) →
    Window.CellTests A θ χ rt

/-- Conditional bridge supplying `Compass` and `Clutch` from `Lit`, `Choreography`, and `Ballet.Theorem`. -/
class SinkBridgeHyp : Prop where
  make_clutch : ∀ [PlaceAPI] [SQ.Soundness] [SQ.Tight] [SQ.PassagePlus] [SQ.Engine]
    {z : Archive} (F : Cab z) (G : Gear z.rankR),
    F.Lit → F.Choreography → Ballet.Theorem →
    ∃ (ξ ε : HReal) (M : Compass F ξ ε) (K : ℝ), Clutch F G ε K

/-- Conditional bridge for `Cab.Lit`, `Cab.Coupons`, and `Cab.Choreography`. -/
class CabLitHyp : Prop where
  lit_and_choreo : ∀ [PlaceAPI] [SQ.Passage] [SQ.PassagePlus]
    {z : Archive} (F : Cab z),
    F.PAS ∧ F.Lease ∧ F.Gauges ∧ F.Coupons ∧ F.Choreography

end Assembly

namespace SharpProtocols

/-- Band mirroring `Sharp.Protocols.Band`. -/
structure Band where
  a : ℝ
  b : ℝ
  pos : 0 < a
  le : a ≤ b

def Band.scale (B : Band) (c : ℝ) (hc : 0 < c) : Band :=
  ⟨c * B.a, c * B.b, mul_pos hc B.pos, mul_le_mul_of_nonneg_left B.le hc.le⟩

def Band.ell (B : Band) : ℝ := B.b - B.a

/-- Wing mirroring `Sharp.Protocols.Wing`. -/
structure Wing where
  base : Band
  m : ℕ
  L : ℕ
  m_pos : 0 < m
  dyadic : ∃ k : ℕ, L = 2 ^ k
  lo : m ≤ L
  hi : L ≤ 2 * m

def Wing.high (t : Wing) : Band :=
  t.base.scale (t.L : ℝ) (by exact_mod_cast (lt_of_lt_of_le t.m_pos t.lo))

structure Wing.Narrow (t : Wing) : Prop where
  short : t.base.b ≤ (3 / 2 : ℝ) * t.base.a

/-- Batch and Kite sink interfaces mirroring `Sharp.Protocols.Sink`. -/
structure Batch where
  cost : ℝ
  e : ℝ

def Wing.deficit (t : Wing) (dimQ rdLog w : ℝ) (x : Batch) : ℝ :=
  (dimQ * (w - rdLog / 2) - (t.m : ℝ) * t.high.ell - x.e) / (dimQ * (t.L : ℝ))

structure Kite where
  wing : ℝ → Wing
  dimQ : ℝ
  rdLog : ℝ
  dimQ_pos : 0 < dimQ

def Kite.LPReach (k : Kite) (C d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (u : ℝ) (x : Batch),
    u ∈ Set.Icc (0 : ℝ) 1 ∧ x.cost ≤ C ∧ (k.wing u).deficit k.dimQ k.rdLog 0 x ≤ d + ε

/-- Cashbox ledger mirroring `Sharp.Protocols.Cashbox`. -/
structure Cashbox where
  balance : ℝ
  floor : ℝ
  nonneg_margin : floor ≤ balance

end SharpProtocols

end Conjectures.Bsd.RcBalletMega
