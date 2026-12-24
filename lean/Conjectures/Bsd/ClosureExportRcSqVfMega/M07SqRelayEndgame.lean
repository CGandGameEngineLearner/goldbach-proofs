import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega.M06SqCore

/-!
Faithful zero-sugar SQ Relay, Route, Sampling, Dice, Correction, Eng,
Endgame, Trio, and VFSweep interfaces.
Adapted from OAI/NumberTheory/RankCircuits/SQ/{Relay,Route,Sampling,Dice,Correction,Eng,Endgame,VF}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.RcSqVfMega.SQ

open NSA Growth Square

namespace Relay

structure PairData {z : Station} {k : Setup z} {I : Type} [Fintype I]
    (q : Sweep k I) (i j : I) where
  profile : z.G.R
  prize : z.G.R
  sigIJ : z.G.R
  sigJI : z.G.R
  unitVol : z.G.R
  unitVol_pos : 0 < unitVol.val
  offsetCost : z.G.R
  delta : z.G.R
  delta_live : z.Live delta
  delta_pos : 0 < delta.val
  ineq : profile.val + prize.val ≤ (sigIJ.val + sigJI.val) / unitVol.val + offsetCost.val
  offset_bound : Grow 2 offsetCost.val (delta.val * q.A₀.val ^ 2)
  prize_bound : Grow 2 prize.val (q.A₀.val ^ 2)

end Relay

def RelayRoundtripAndPrizeBound : Prop :=
  ∀ {z : Station} {k : Setup z} {I : Type} [Fintype I] {q : Sweep k I}
    {i j : I} (pd : Relay.PairData q i j),
    (∃ e : HReal, Grow 2 e (pd.delta.val * q.A₀.val ^ 2) ∧
      pd.profile.val + pd.prize.val ≤ (pd.sigIJ.val + pd.sigJI.val) / pd.unitVol.val + e) ∧
    Grow 2 pd.prize.val (q.A₀.val ^ 2)

namespace Sampling

structure Register (n : ℕ) where
  bits : Fin n → Bool
  mask : Fin n → Bool
  count : ℕ
  count_eq : count = ((Finset.univ.filter (fun i : Fin n => mask i && bits i)).card)

structure Panel (n : ℕ) where
  start : Register n
  finish : Register n
  active : ∀ i : Fin n, start.mask i = true → finish.mask i = true
  stable : ∀ i : Fin n, start.mask i = true → start.bits i = finish.bits i

end Sampling

namespace Dice

structure Scene (I : Type) [Fintype I] where
  weight : I → ℝ
  score : I → ℝ
  active : I → Prop
  weight_nonneg : ∀ i : I, 0 ≤ weight i
  inactive_zero : ∀ i : I, ¬ active i → score i = 0

structure Win (I : Type) [Fintype I] (S : Scene I) where
  budget : ℝ
  budget_nonneg : 0 ≤ budget
  escrow : ℝ
  escrow_le : escrow ≤ budget
  total_le : ∑ i : I, S.weight i * S.score i ≤ escrow

end Dice

namespace Correction

structure Wheel (I : Type) where
  angle : I → ℝ
  cost : I → ℝ
  cost_nonneg : ∀ i : I, 0 ≤ cost i
  optimal : I → Prop
  exists_optimal : ∃ i : I, optimal i

end Correction

def SamplingRegisterAndDiceCov : Prop :=
  (∀ {n : ℕ} (P : Sampling.Panel n), P.start.count ≤ P.finish.count) ∧
  (∀ {I : Type} [Fintype I] (S : Dice.Scene I) (W : Dice.Win I S),
    ∑ i : I, S.weight i * S.score i ≤ W.budget) ∧
  (∀ {I : Type} (w : Correction.Wheel I), ∃ i : I, w.optimal i ∧ 0 ≤ w.cost i)

namespace Eng

structure Board (z : Station) (I : Type) where
  s : I → Slot
  d : I → HReal
  Flags : Type
  flagAt : Flags → ∀ i : I, (z.X (s i)).Flag
  Valid : SQ.Setup z → Scale → HReal → HReal → HReal → Slot →
    (z.X hiSlot).Flag → (z.X hiSlot).Flag → Flags → Flags → Prop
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
    {X Y : (z.X hiSlot).Flag} {x y : Q.Flags},
    Q.Valid k m ε lam b a X Y x y →
    ∃ R : Q.Flags, Award Q k m ε lam b τ x y R

end Eng

class EndgameRefAPI : Prop where
  exists_ref : ∀ {z : Station} {k : SQ.Setup z} {I : Type} [Fintype I] {Q : Eng.Board z I}
    {m : Scale} {ε lam b τ : HReal} {a : Slot}
    {X Y : (z.X hiSlot).Flag} {x y : Q.Flags},
    Q.Valid k m ε lam b a X Y x y →
    ∃ R : Q.Flags,
      (∀ i, (z.X (Q.s i)).box (Q.flagAt R i) (10 * m.v)) ∧
      (∀ i, m.Mod (k.energy (Q.s i) (Q.flagAt R i)).val) ∧
      (∀ i, Much 2 ((z.X (Q.s i)).nd (Q.flagAt R i) (Q.flagAt y i)).val ε) ∧
      (∀ (i : I) (T : (z.X (Q.s i)).Flag),
        (z.X (Q.s i)).nudged T (Q.flagAt R i) (Q.d i / 3) →
        AlmostLE 2 (Q.score k ε lam i (Q.flagAt x i) (Q.flagAt R i) T)
          (τ + 1000 * Q.blemish k ε i))

def EndgameAwardAndEngine : Prop :=
  Eng.Engine

structure Trio {z : Station} (k : Setup z) where
  high : Slot
  low : Fin 2 → Slot
  high_good : high.Good k.f
  low_good : ∀ i : Fin 2, (low i).Good k.f
  A : HReal
  Target : ∀ s : Slot, (z.X s).Flag → Prop
  Response : (z.X high).Flag → (∀ i : Fin 2, (z.X (low i)).Flag) →
    k.space.Sub → (z.X high).Flag → (∀ i : Fin 2, (z.X (low i)).Flag) → Prop

class VFSweep : Prop where
  sweep : ∀ {z : Station} {k : Setup z} (q : Trio k) (I : Obj) [Testable I]
    (H : I.El → (z.X q.high).Flag) (L : I.El → ∀ i : Fin 2, (z.X (q.low i)).Flag),
    ∃ (Z : I.El → k.space.Sub)
      (YH : I.El → (z.X q.high).Flag)
      (YL : I.El → ∀ i : Fin 2, (z.X (q.low i)).Flag),
      ∀ b : I.El, q.Target q.high (H b) → (∀ i, q.Target (q.low i) (L b i)) →
        q.Response (H b) (L b) (Z b) (YH b) (YL b)

class TrioRunAPI : Prop where
  run_trio : ∀ {z : Station} {k : Setup z} (q : Trio k) (I : Obj) [Testable I]
    (H : I.El → (z.X q.high).Flag) (L : I.El → ∀ i : Fin 2, (z.X (q.low i)).Flag),
    ∃ (Z : I.El → k.space.Sub)
      (YH : I.El → (z.X q.high).Flag)
      (YL : I.El → ∀ i : Fin 2, (z.X (q.low i)).Flag),
      ∀ b : I.El, q.Target q.high (H b) → (∀ i, q.Target (q.low i) (L b i)) →
        q.Response (H b) (L b) (Z b) (YH b) (YL b)

def VfSweepProvider : Prop :=
  VFSweep

end Conjectures.Bsd.RcSqVfMega.SQ
