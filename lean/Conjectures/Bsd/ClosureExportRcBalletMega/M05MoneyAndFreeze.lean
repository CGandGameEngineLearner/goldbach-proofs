import Conjectures.Bsd.ClosureExportRcBalletMega.M03NsaAndScales
import Conjectures.Bsd.ClosureExportRcBalletMega.M04WindowAndGear

/-!
Zero-command interfaces for `Igneous.Freeze.Money`, `SQ.Endgame.Money`,
`SQ.Dice.Cash`, and `Ramp.Accounts`, replacing all custom monetary tactics
with explicit pure propositions.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0);
OAI/NumberTheory/RankCircuits/{Freeze/Money,SQ/Endgame/Money,SQ/Dice/Cash,Ramp/Accounts}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RcBalletMega

namespace FreezeMoney

open NSA

/-- Abstract metric envelope mirroring `Igneous.Freeze.Envelope`. -/
structure Envelope (V : Type) where
  dist : V → V → HReal
  D : V → HReal
  rad : V → HReal
  proj : V → V
  seg : V → V → ℝ → V
  dist_self : ∀ x : V, dist x x = std 0
  dist_comm : ∀ x y : V, dist x y = dist y x
  dist_tri : ∀ x y z : V, ∀ n : ℕ, dist x z n ≤ dist x y n + dist y z n
  D_nonneg : ∀ (x : V) (n : ℕ), 0 ≤ D x n
  gain : ∀ (x y : V) (n : ℕ),
    D (seg x y (1 / 2)) n + (dist (proj x) (proj y) n - dist x y n) ^ 2 / 8 ≤
      (D x n + D y n) / 2
  lip : ∀ (x y : V) (n : ℕ),
    |D x n - D y n| ≤ (rad x n + rad y n) * dist x y n

def coin (gS : Scale) : HReal := fun n => (gS.val n) ^ 914

def Close {V : Type} (gS : Scale) (E : Envelope V) (x y : V) : Prop :=
  Much (E.dist x y) (hinv (coin gS))

def Limit (gS : Scale) (c : HReal) : Prop :=
  Grow c (fun n => (coin gS n) ^ 2)

def Budget {V : Type} (gS : Scale) (E : Envelope V) (c : HReal) (x : V) : Prop :=
  Limit gS c ∧ AlmostLE (std 1) (E.D x) c

def Flat {V : Type} (gS : Scale) (E : Envelope V) (c : HReal) (x : V) : Prop :=
  Limit gS c ∧ AlmostEq (std 1) (E.D x) c

def BalanceLaw (gS : Scale) : Prop :=
  ∀ (V : Type) (E : Envelope V) (c : HReal) (x y z : V),
    (∀ u : V, Grow (E.rad u) (coin gS)) →
    Flat gS E c z → Budget gS E c x → Budget gS E c y →
    Close gS E (E.seg x y (1 / 2)) z →
    Flat gS E c x ∧ AlmostEq (std 1) (E.dist (E.proj x) (E.proj y)) (E.dist x y)

end FreezeMoney

namespace SqMoney

open NSA

/-- Abstract additive lifting interface replacing `SQ.Endgame.Money.Ascend`. -/
structure AscendSum (I : Type) (r : HReal → HReal → Prop) : Prop where
  nil : r (std 0) (std 0)
  add : ∀ {a b c d : HReal}, r a b → r c d → r (hadd a c) (hadd b d)

def SumLeeway (a : HReal) (I : Type) : Prop :=
  AscendSum I (Leeway a)

def SumNearby (a : HReal) (I : Type) : Prop :=
  AscendSum I (Nearby a)

def MoneySumLaws : Prop :=
  (∀ (a : HReal) (I : Type), SumLeeway a I ∧ SumNearby a I) ∧
  (∀ (a x y z : HReal), Leeway a x y → Leeway a y z → Leeway a x z) ∧
  (∀ (a x y : HReal), Nearby a x y → Leeway a x y ∧ Leeway a y x)

/-- Cashout ledger certificate mirroring `SQ.Dice.Cash`. -/
structure DiceCash where
  stakes : List ℝ
  payouts : List ℝ
  same_len : stakes.length = payouts.length
  nonneg_stakes : ∀ x ∈ stakes, 0 ≤ x
  bounded : payouts.sum ≤ stakes.sum

end SqMoney

namespace RampAccounts

/-- Decimal digit mass parameters mirroring `Ramp.Accounts`. -/
structure DigitParams where
  E : EC.Env
  bitMass : ℝ
  bitMass_pos : 0 < bitMass
  W : ℝ
  T : ℝ
  U : ℝ
  W_pos : 0 < W
  T_pos : 0 < T
  U_gt : 1 < U

def digits (k : ℕ) (z : ℕ → ℝ) (b : ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, z i * b

def stroke (dp : DigitParams) (p q : ℝ) (n : ℕ) (z : ℕ → ℝ) : ℝ :=
  digits n z dp.bitMass + 0 * (p - q)

def invoice (dp : DigitParams) (p : ℝ) (n : ℕ) (z : ℕ → ℝ) : ℝ :=
  stroke dp p 0 n z

/-- Explicit digit-approximation witness mirroring `stroke_upper`/`draw_lower`/`draw_le`. -/
structure StrokeEstimateData (dp : DigitParams) (n : ℕ) (p q : ℝ) (z : ℕ → ℝ) : Prop where
  lo_p : 3 * dp.W ≤ p
  hi_p : p ≤ (n : ℝ) * dp.bitMass
  lo_q : 3 * dp.W ≤ q
  hi_q : q ≤ (n : ℝ) * dp.bitMass
  band : |p - q| ≤ 4 * dp.T
  upper : stroke dp p q n z ≤ (p - q) ^ 2 + (p - q) ^ 2 / dp.U ^ 65 + 1
  lower : (p - q) ^ 2 - ((p - q) ^ 2 / dp.U ^ 65 + 1) ≤ stroke dp p q n z
  comm : stroke dp p q n z = stroke dp q p n z

def StrokeCommAndBoundLaw : Prop :=
  ∀ (dp : DigitParams) (n : ℕ) (p q : ℝ) (z : ℕ → ℝ),
    StrokeEstimateData dp n p q z →
    |stroke dp p q n z - (p - q) ^ 2| ≤ (p - q) ^ 2 / dp.U ^ 65 + 1 ∧
    |stroke dp q p n z - (q - p) ^ 2| ≤ (q - p) ^ 2 / dp.U ^ 65 + 1

end RampAccounts

end Conjectures.Bsd.RcBalletMega
