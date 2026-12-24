import Conjectures.Bsd.ClosureExportErUpperMegaA.M06SqInterfaces

/-!
Faithful zero-sugar SQ.Eng.Engine, VF.{Output,Junction,Dawn,Producer}, and
Tunnel.Rails interfaces.
Adapted from OAI/NumberTheory/RankCircuits/{SQ/Eng/Contract,VF/{Output,Dawn,Producer},Tunnel/Stand}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaA

open Conjectures.Bsd.ErUpperMegaA.NSA Conjectures.Bsd.ErUpperMegaA.Growth
open Conjectures.Bsd.ErUpperMegaA.ScaleSeq Conjectures.Bsd.ErUpperMegaA.Square

namespace SQ.Eng

structure Board (z : Station) (I : Type) where
  s : I → Slot
  d : I → HReal
  Flags : Type
  flagAt : Flags → ∀ i : I, (z.X (s i)).Flag
  Valid : SQ.Setup z → Scale → HReal → HReal → HReal → Slot →
    (z.X ⟨1, 2, 1, by norm_num, by norm_num, by norm_num⟩).Flag →
    (z.X ⟨1, 2, 1, by norm_num, by norm_num, by norm_num⟩).Flag →
    Flags → Flags → Prop
  Routes : SQ.Setup z → Type → Type
  Ideal : HReal → Flags → Flags → Prop
  Echo : SQ.Setup z → Scale → HReal → HReal → HReal → HReal → Flags → Flags → Prop
  score : SQ.Setup z → HReal → HReal → ∀ i : I, (z.X (s i)).Flag → (z.X (s i)).Flag → (z.X (s i)).Flag → HReal
  blemish : SQ.Setup z → HReal → I → HReal
  h : HReal → HReal
  v : HReal → HReal
  j : SQ.Setup z → HReal → HReal
  reward : ∀ {k : SQ.Setup z} {E : Type}, Routes k E → Flags → Flags → HReal

structure Award {z : Station} {I : Type} [Fintype I] (Q : Board z I) (k : SQ.Setup z)
    (m : Scale) (ε lam b τ : HReal) (x y R : Q.Flags) : Prop where
  box : ∀ i, (z.X (Q.s i)).box (Q.flagAt R i) (10 * m.v)
  cost : ∀ i, m.Mod (k.energy (Q.s i) (Q.flagAt R i)).val
  near : ∀ i, Much 2 ((z.X (Q.s i)).nd (Q.flagAt R i) (Q.flagAt y i)).val ε
  single : ∀ (i : I) (T : (z.X (Q.s i)).Flag),
    (z.X (Q.s i)).nudged T (Q.flagAt R i) (Q.d i / 3) →
    AlmostLE 2 (Q.score k ε lam i (Q.flagAt x i) (Q.flagAt R i) T)
      (τ + 1000 * Q.blemish k ε i)

class Engine : Prop where
  award : ∀ {z : Station} {k : SQ.Setup z} {I : Type} [Fintype I] {Q : Board z I}
    {m : Scale} {ε lam b τ : HReal} {a : Slot}
    {X Y : (z.X ⟨1, 2, 1, by norm_num, by norm_num, by norm_num⟩).Flag}
    {x y : Q.Flags},
    Q.Valid k m ε lam b a X Y x y →
    ∃ R : Q.Flags, Award Q k m ε lam b τ x y R

end SQ.Eng

namespace VF

def allowance (s : Slot) : HReal :=
  Q 4200 * ((1 + s.nu) * (s.mu + wickRatio) + s.self)

def dial : HReal := amplitude / Q 3500

structure Output (z : Archive) where
  Y : ∀ s : Slot, (z.main.X s).Flag
  K : ∀ x : HReal, (z.main.Vsec x).Flag

structure Junction (z : Archive) (o : Output z) (b : Slot → HPrime → z.main.G.R) : Prop where
  nonneg : ∀ {s : Slot}, s.Good pin → ∀ p, z.main.Has p → 0 ≤ (b s p).val
  sum : ∀ {s : Slot}, s.Good pin →
    AlmostLE z.main.G.v (b s z.main.q).val (allowance s)
  lowHigh : ∀ {L H s t : Slot} {p : HPrime} {k : HNat},
    L.Good pin → H.Good pin → Slot.le s L → Slot.le t H →
    Much 2 1 p.num → pin.Mod p.num → z.main.Pairing s t p k → ∀ u : HReal,
    let lCut := (z.main.X L).cut (o.Y L) u
    let hCut := (z.main.X H).cut (o.Y H) u
    ((z.main.X L).subLeak lCut lCut).val ≤ (b L p).val ∧
    ((z.main.X H).subLeak hCut hCut).val ≤ (b H p).val

structure Dawn (z : Archive) (o : Output z) : Prop where
  onY : ∀ s, (z.main.X s).box (o.Y s) amplitude
  onK : ∀ x, (z.main.Vsec x).box (o.K x) amplitude
  stable31 : ∀ {s : Slot}, s.Good pin → ∀ u : HReal,
    z.main.Stable s (QS 31000000) ((z.main.X s).cut (o.Y s) u)
  res : ∀ {s t : Slot}, s.Good pin → t.Good pin → Slot.le t s → ∀ u : HReal,
    (z.main.res s t).image ((z.main.X s).cut (o.Y s) u) =
      (z.main.X t).cut (o.Y t) u
  length : ∀ {s t : Slot}, s.Good pin → t.Good pin → ∀ u : HReal,
    AlmostEq (z.main.G.res pin.v).val
      (((z.main.X s).subDim ((z.main.X s).cut (o.Y s) u)).val / s.mu)
      (((z.main.X t).subDim ((z.main.X t).cut (o.Y t) u)).val / t.mu)
  budget : ∀ {s : Slot}, s.Good pin → ∀ u : HReal,
    AlmostLE z.main.G.v
      (-(z.main.curve.bundleD (z.main.slotBundle s 0 ⟨fun _ => 0, True⟩)
        ((z.main.X s).cut (o.Y s) u)).val)
      (allowance s)
  junction : ∃ b, Junction z o b
  lengthK : ∀ {s : Slot} {x : HReal}, s.Good pin → Station.Wide x → ∀ u : HReal,
    AlmostEq (z.main.G.res gS.v).val
      (((z.main.Vsec x).subDim ((z.main.Vsec x).cut (o.K x) u)).val / x)
      (((z.main.X s).subDim ((z.main.X s).cut (o.Y s) u)).val / s.mu)
  budgetK : ∀ {x : HReal}, Station.Wide x → ∀ u : HReal,
    AlmostLE z.main.G.v
      (-(z.main.curve.bundleD (z.main.secBundle x) ((z.main.Vsec x).cut (o.K x) u)).val / x)
      (Q 4200)

def hiSlot : Slot := ⟨1, 2, 1, by norm_num, by norm_num, by norm_num⟩

def lowCost (z : Archive) (s : Slot) (T : (z.main.X s).Flag) : HReal :=
  (z.main.curve.bundleHeight (z.main.slotBundle s 0 ⟨fun _ => 0, True⟩) T).val

def sectionCost (z : Archive) (x : HReal) (K : (z.main.Vsec x).Flag) : HReal :=
  (z.main.curve.bundleHeight (z.main.secBundle x) K).val

def highCost (z : Archive) (X : (z.main.X hiSlot).Flag) : HReal :=
  (z.main.curve.bundleHeight (z.main.slotBundle hiSlot 0 ⟨fun _ => 0, True⟩) X).val

def outlook (z : Archive) (s : Slot) (X : (z.main.X hiSlot).Flag) (T : (z.main.X s).Flag) : HReal :=
  lowCost z s T + (highCost z X) ^ 2 / 2

structure Forecast (z : Archive) (X : (z.main.X hiSlot).Flag) (o : Output z)
    (s : Slot) (F : (z.main.X s).Flag) : Prop where
  onDial : (z.main.X s).box F amplitude
  budget : ∀ u : HReal,
    -(z.main.curve.bundleD (z.main.slotBundle s 0 ⟨fun _ => 0, True⟩)
      ((z.main.X s).cut F u)).val / (wickRatio * s.nu) ≤ Q 4200
  near : AlmostEq (z.main.G.res mist.v).val ((z.main.X s).nd F (o.Y s)).val 0
  optimal : ∀ T : (z.main.X s).Flag, (z.main.X s).box T amplitude →
    AlmostLE (z.main.G.res mist.v).val (outlook z s X F) (outlook z s X T)

structure Produced (z : Archive) (X : (z.main.X hiSlot).Flag) (o : Output z) : Prop
    extends Dawn z o where
  forecast : ∀ {s : Slot}, Station.Low s → ∃ F, Forecast z X o s F
  height : ∀ {x : HReal}, Station.Wide x →
    AlmostLE (z.main.G.res mist.v).val (sectionCost z x (o.K x)) (highCost z X)

def Ready (z : Archive) (X : (z.main.X hiSlot).Flag) : Prop :=
  (z.main.X hiSlot).box X amplitude ∧
  ∀ u : HReal, z.main.Stable hiSlot (QS 31000000) ((z.main.X hiSlot).cut X u)

class Producer : Prop where
  run : ∀ (z : Archive) (I : NSA.Obj.{0}) [Testable I] (X : I.El → (z.main.X hiSlot).Flag),
    ∃ o : I.El → Output z, ∀ i, Ready z (X i) → Produced z (X i) (o i)

end VF

namespace Tunnel

structure Bar (z : Archive) where
  expense : ∀ {s : Slot}, (z.main.X s).Flag → z.main.G.R
  base : z.main.G.R
  base_pos : 0 < base.val
  top_ok : Prop
  bot_ok : Prop
  nonneg : ∀ {s : Slot} (F : (z.main.X s).Flag), 0 ≤ (expense F).val
  sort_ok : ∀ {s : Slot} (X Y : (z.main.X s).Flag),
    AlmostLE gS.v (-((expense X).val + (expense Y).val) / base.val) 0
  sum_ok : ∀ {s : Slot} (X Y : (z.main.X s).Flag),
    AlmostLE gS.v (-((expense ((z.main.X s).addFlag X Y)).val) / base.val) 0

class Rails : Prop where
  wealth : ∀ z : Archive, z.main.warm
  good : ∀ (z : Archive) (b : Bar z), b.top_ok ∧ b.bot_ok
  cheap : ∀ (z : Archive) (b : Bar z) {s : Slot} (F : (z.main.X s).Flag),
    AlmostLE brisk.v (b.expense F).val 0

end Tunnel

end Conjectures.Bsd.ErUpperMegaA
