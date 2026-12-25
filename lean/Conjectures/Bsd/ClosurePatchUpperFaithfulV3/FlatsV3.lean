import Conjectures.Bsd.ClosurePatchUpperFaithfulV2
import Conjectures.Bsd.ClosurePatchUpperFaithfulV3.EViewPaidV3

/-!
Faithful v3 repair for FlatsStampDeployBarrier:
- TripV3 and BarrierAPIV3 use verbatim EViewV3 / PaidV3 / NearV3 / railViewV3 /
  returnRailV3, completely eliminating the FreeViewV2 refutation
  (Conjectures.Cuts.Refute3cdf4399cd02ba2dee14926c).
- StampSoundV3, StampOffersV3, and StampAPIV3 upgrade balance from the
  divergent HwCoreMega.Flats.Balance to verbatim OAI BalanceV3 (with EntV3).

Note: DeployAPIV2 and HasGates (from V2) are retained unchanged; their
weakened (non-refutable) abstractions are documented in the audit report.

Sources (openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0):
- OAI/NumberTheory/HeckeWeil/Flats/{TripSpec,Goal,StampSpec,Balance,Near,Paid}.lean

No extra theorems, lemmas, or typeclass instances are declared in this module.
-/

noncomputable section

namespace Conjectures.Bsd.PatchUpperFaithfulV3.V3

open Conjectures.Bsd.PatchUpperFaithfulV2
open scoped Classical

/-- Cheap trip from pole to pole, up to small and divisible errors.
Verbatim mirror of OAI.NumberTheory.HeckeWeil.Flats.Scale.Trip. -/
def TripV3 (c : V2.FlatsScaleV2) : Prop :=
  ∃ n ≤ c.E, c.E ≤ n + c.E / c.r ^ V2.shieldV2 900 ∧
  ∃ (A : Type) (_ : Finite A), Nat.card A = 2 ^ n ∧
  ∃ d : (TipV3 c.k → A) → ℚ,
    (∀ x, NearV3 (c.r * c.E) (returnRailV3 x) (d x)) ∧
    (∀ x, |d x| ≤ (2 : ℚ) ^ (c.E * c.s ^ V2.shieldV2 500)) ∧
    PaidV3 (railViewV3 c.k A) d
      ((V2.fullPriceV2 c : ℝ) - (V2.tripSaveV2 c : ℝ))

/-- Closing barrier API using faithful EViewV3 / PaidV3 / NearV3.
Verbatim mirror of OAI.NumberTheory.HeckeWeil.Flats.BarrierAPI. -/
def BarrierAPIV3 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Conjectures.Bsd.HwCoreMega.Flats.EucFlat k →
    V2.LargeV2 k (fun c => ¬ TripV3 c)

/-- Full Stamp.Sound using verbatim OAI BalanceV3 (with EntV3 divisibility). -/
structure StampSoundV3 (M : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Market)
    {D : Type} [Fintype D]
    (r : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Request M.S D)
    (N L H B w b : ℕ) (F : V2.StampFormV2 M.S M.A r.width w b) : Prop where
  total : ∀ x : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Pins r.width,
    letI := M.finS
    letI := M.finA
    (∑ᶠ k : {k : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Key M.A w b // F.valid k},
      F.ticket k.val x) = Conjectures.Bsd.HwCoreMega.Flats.Stamp.ask x
  balance : ∀ x : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Pins r.width,
    letI := M.finS
    letI := M.finA
    ∀ [Fintype {k : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Key M.A w b // F.valid k}],
      BalanceV3 L H (N * r.mass)
        (fun k : {k // F.valid k} => k.val.lo.val)
        (fun k : {k // F.valid k} => k.val.hi.val)
        (fun k : {k // F.valid k} => F.ticket k.val x)
  locality : ∀ (s : M.S) (k : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Key M.A w b),
    F.valid k →
    ∀ (x x' : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Pins r.width)
      (y y' : ∀ a : M.A, V2.FlatsBits (k.width a).val),
      (∀ i t, r.edge i t = s → x i t = x' i t) →
      (∀ a t, M.edge a t = s → y a = y' a) →
      F.digit k x y s = F.digit k x' y' s
  widths : ∀ k, F.valid k →
    letI := M.finA
    (∑ a : M.A, (k.width a).val) ≤ N * r.mass
  mark : ∀ k, F.valid k → Conjectures.Bsd.HwCoreMega.Flats.Stamp.marked M k ≤ r.mark
  price : ∀ k, F.valid k → ∀ z : ℝ, Conjectures.Bsd.HwCoreMega.Flats.Stamp.Quote M r z →
    Conjectures.Bsd.HwCoreMega.Flats.Stamp.charges M k ≤
      z + (M.ε : ℝ) * r.mass + (N : ℝ) * ((k.lo.val : ℝ) + (k.hi.val : ℝ)) + (B : ℝ)
  test_gates : V2.HasGates F.valid (V2.hardwareV2 w b B)
  sign_gates : ∀ s : M.S, V2.HasGates
    (fun pt : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Key M.A w b ×
      Conjectures.Bsd.HwCoreMega.Flats.Stamp.Pins r.width × (M.A → V2.FlatsBits w) =>
      F.sign s pt.1 pt.2.1 pt.2.2) (V2.hardwareV2 w b B)

def StampOffersV3 (M : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Market)
    (D : Type) [Fintype D] (N L H B : ℕ) : Prop :=
  ∀ (r : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Request M.S D) (w b : ℕ),
    N * r.mass ≤ w → B * r.mass ≤ b →
    ∃ F : V2.StampFormV2 M.S M.A r.width w b, StampSoundV3 M r N L H B w b F

def StampAPIV3 : Prop :=
  ∀ M : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Market, ∃ N : ℕ, 0 < N ∧
    ∀ (D : Type) [Fintype D] (L H : ℕ), 0 < L → 0 < H →
      ∃ B : ℕ, 0 < B ∧ StampOffersV3 M D N L H B

/-- Faithful v3 Flats bundle replacing BarrierAPIV2 (and StampAPIV2 balance). -/
def FlatsStampDeployBarrierV3 : Prop :=
  Conjectures.Bsd.HwCoreMega.Flats.FlatsSpecAPI ∧
  StampAPIV3 ∧
  V2.DeployAPIV2 ∧
  BarrierAPIV3

end Conjectures.Bsd.PatchUpperFaithfulV3.V3
