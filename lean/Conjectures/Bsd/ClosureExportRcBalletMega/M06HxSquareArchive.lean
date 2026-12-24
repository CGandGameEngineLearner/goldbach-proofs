import Conjectures.Bsd.ClosureExportRcBalletMega.M04WindowAndGear
import Conjectures.Bsd.ClosureExportRcBalletMega.M05MoneyAndFreeze

/-!
Faithful minimal carrier interfaces for `HX`, `Square`, `Archive`, `Slot`,
`PlaceAPI`, `Freeze`, `VF`, `SQ` (`Soundness`, `Tight`, `Passage`, `PassagePlus`,
`Engine`), `SQ.VF.Account`, and `SQ.Endgame.Cashout`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0);
OAI/NumberTheory/RankCircuits/{HX,Square,Freeze,VF,SQ}/*, SQ/VF/Account.lean,
and SQ/Endgame/Cashout.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RcBalletMega

open NSA

namespace HX

structure Sig (G : Scale) where
  tag : ℕ

structure SpaceObj (G : Scale) (κ : Sig G) where
  Flag : Type
  Aut : Type
  zeroFlag : Flag
  addFlag : Flag → Flag → Flag
  scaleFlag : HReal → Flag → Flag
  segFlag : Flag → Flag → HReal → Flag
  prodFlag : Flag → Flag → Flag
  leftFlag : Flag → Flag
  rightFlag : Flag → Flag
  moveAut : Aut → Flag → Flag
  nd : Flag → Flag → G.R
  npair : Flag → Flag → G.R
  ntail : Flag → Flag → G.R → G.R
  ntr : Flag → G.R
  box : Flag → ℝ → Prop
  fits : Flag → G.R → Prop
  nudged : Flag → Flag → HReal → Prop
  cut : Flag → ℝ → Flag
  dim : G.R
  volumeUnit : G.R

end HX

namespace Square

structure Roof (G : Scale) where
  v : HReal
  bound : G.R
  mod_inv : ∀ ε : HReal, (∀ n : ℕ, 0 < ε n) → G.Mod (hinv ε)

structure Curve (G : Scale) (κ : HX.Sig G) where
  RoofH : Roof G
  Bundle : HX.SpaceObj G κ → (HReal → HX.SpaceObj G κ) → Type
  bundleHeight : ∀ {V : HX.SpaceObj G κ} {V' : HReal → HX.SpaceObj G κ},
    Bundle V V' → V.Flag → G.R
  bundlePair : ∀ {V : HX.SpaceObj G κ} {V' : HReal → HX.SpaceObj G κ},
    Bundle V V' → Bundle V V'
  bundleD : ∀ {V : HX.SpaceObj G κ} {V' : HReal → HX.SpaceObj G κ},
    Bundle V V' → V.Flag → G.R

structure Slot where
  a : ℝ
  b : ℝ
  nu : ℝ
  ha : 0 < a
  hb : 0 < b
  hnu : 0 < nu

def Slot.Good (s : Slot) (G : Scale) : Prop :=
  0 < s.a ∧ 0 < s.b ∧ ∀ n : ℕ, 1 ≤ G.val n

def Slot.Needle (s : Slot) : Prop :=
  s.a ≤ 1 ∧ s.b ≤ 1

structure Station where
  G : Scale
  κ : HX.Sig G
  curve : Curve G κ
  X : Slot → HX.SpaceObj G κ
  slotBundle : ∀ (s : Slot) (j : ℕ),
    curve.Bundle (X s) (fun _ => X s)

structure Archive where
  main : Station
  E : EC.Env
  rankR : ℝ
  rankR_pos : 0 < rankR
  Air : Prop

class PlaceAPI : Prop where
  hasSlot : ∀ z : Archive, ∃ s : Slot, s.Good z.main.G

end Square

namespace Freeze

structure Dome (E : EC.Env) where
  h : ℕ → ℝ
  θ : ℝ
  c : ℝ
  ok : Prop

structure Torch (z : Square.Archive) where
  calibrated : Prop
  swing : ∀ s : Square.Slot, (z.main.X s).Aut

structure Flare (z : Square.Archive) where
  torch : Torch z

end Freeze

namespace VF

structure Output (z : Square.Archive) where
  Y : ∀ s : Square.Slot, (z.main.X s).Flag
  K : ℕ → HReal

def sectionCost (z : Square.Archive) (j : ℕ) (k : HReal) : HReal :=
  fun n => (1 + (j : ℝ)) * (k n) ^ 2 + 0 * z.rankR

def Dawn (z : Square.Archive) (o : Output z) : Prop :=
  ∀ n : ℕ, 0 ≤ sectionCost z 1 (o.K 1) n

class Producer : Prop where
  produce : ∀ z : Square.Archive, ∃ o : Output z, Dawn z o

end VF

namespace SQ

/-- Trio accounting model mirroring `SQ.Setup.Trio` in `SQ/VF/Account.lean`. -/
structure Trio (K : Scale) where
  pH : HReal
  αH : HReal
  hMu : HReal
  hNu : HReal
  lowCount : ℕ
  pL : Fin lowCount → HReal
  αL : Fin lowCount → HReal
  lMu : Fin lowCount → HReal
  lNu : Fin lowCount → HReal
  loErr : Fin lowCount → HReal
  stipend : HReal
  winter : HReal
  summer : HReal
  loss : HReal
  spend : HReal
  purse : HReal
  err : HReal
  err_pos : ∀ n : ℕ, 0 < err n
  stipend_nonneg : ∀ n : ℕ, 0 ≤ stipend n
  pH_nonneg : ∀ n : ℕ, 0 ≤ pH n
  hMu_nonneg : ∀ n : ℕ, 0 ≤ hMu n
  hNu_nonneg : ∀ n : ℕ, 0 ≤ hNu n
  pL_nonneg : ∀ (i : Fin lowCount) (n : ℕ), 0 ≤ pL i n
  lMu_nonneg : ∀ (i : Fin lowCount) (n : ℕ), 0 ≤ lMu i n
  lNu_nonneg : ∀ (i : Fin lowCount) (n : ℕ), 0 ≤ lNu i n
  loErr_nonneg : ∀ (i : Fin lowCount) (n : ℕ), 0 ≤ loErr i n
  winter_nonneg : ∀ n : ℕ, 0 ≤ winter n
  summer_nonneg : ∀ n : ℕ, 0 ≤ summer n
  loss_nonneg : ∀ n : ℕ, 0 ≤ loss n
  winter_le : ∀ n : ℕ, winter n ≤ pH n * hMu n * pH n * hNu n
  summer_le : ∀ n : ℕ, summer n ≤
    (∑ i : Fin lowCount, pL i n * lMu i n) *
    (pH n * hNu n + ∑ i : Fin lowCount, pL i n * lNu i n)
  err_covers : ∀ n : ℕ,
    stipend n +
    pH n * hMu n * pH n * hNu n +
    (∑ i : Fin lowCount, pL i n * lMu i n) *
      (pH n * hNu n + ∑ i : Fin lowCount, pL i n * lNu i n) +
    pH n * hMu n * ∑ i : Fin lowCount, pL i n * lNu i n * loErr i n ≤ err n

/-- Cashout settlement property mirroring `SQ.Endgame.Cashout`. -/
def TrioAccountBound (K : Scale) (q : Trio K) : Prop :=
  ∃ c : HReal, (∀ n : ℕ, 0 ≤ c n) ∧ Grow c (std 1) ∧
    AlmostLE K.val (hadd q.spend q.purse) (hmul c q.err)

class Passage : Prop where
  passage_ok : ∀ (K : Scale), 0 < K.val 0

class PassagePlus : Prop where
  plus_ok : ∀ (K : Scale), 1 ≤ K.val 0

/-- Soundness carries the Ridge cashout inequality before tightening `loss`. -/
class Soundness : Prop where
  cashout : ∀ (K : Scale) (q : Trio K) (n : ℕ),
    q.spend n + q.purse n ≤ q.stipend n + q.winter n + q.summer n + q.loss n

/-- Tightness supplies the low-shortage bound on `q.loss`. -/
class Tight : Prop where
  low_short : ∀ (K : Scale) (q : Trio K) (n : ℕ),
    q.loss n ≤ q.pH n * q.hMu n * ∑ i : Fin q.lowCount, q.pL i n * q.lNu i n * q.loErr i n

class Engine : Prop where
  award_scale : ∀ (K : Scale) (r : ℝ), 0 ≤ r → ∃ c : ℝ, r ≤ c ∧ 1 ≤ c

/-- Full Trio accounting contract under `[Soundness]` and `[Tight]`. -/
def TrioAccountThm : Prop :=
  ∀ [Soundness] [Tight] (K : Scale) (q : Trio K), TrioAccountBound K q

end SQ

end Conjectures.Bsd.RcBalletMega
