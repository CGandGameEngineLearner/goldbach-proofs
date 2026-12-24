import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega.M07SqRelayEndgame

/-!
Faithful zero-sugar Archive, VF core (Output, Junction, Dawn, Forecast,
Produced, Ready, Producer), and VF.Forge (Sleet, Kindled, Chilled, Fired,
Solver) interfaces.
Adapted from OAI/NumberTheory/RankCircuits/VF/{Output,Dawn,Producer,Moreau,Envelope,Crest}
and OAI/NumberTheory/RankCircuits/VF/Forge/{Cool,Kindled,Fired,Solver}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.RcSqVfMega

open NSA Growth Square

namespace Freeze

abbrev Dot (E : EC.Env) : Type := Fin E.r

structure Dome (E : EC.Env) where
  coord : Dot E → ℝ
  shear : ℝ
  charge : ℝ
  diagonal : Prop

def KeysPad (E : EC.Env) : Obj := fixed (Dot E → Bool)

structure Torch (main : Station) where
  swing : ∀ s : Slot, HNat → (main.X s).Aut
  calibrated : Prop

end Freeze

structure Filing where
  E : EC.Env
  effective : Prop
  Spect : Obj
  even : Prop
  spect_mod : gS.Mod (hlog (ofHNat (hcard Spect)))
  K0 : HReal
  bound_K0 : 1 ≤ K0 ∧ Grow 2 K0 1
  params : Station

structure Archive extends Filing where
  main : Station
  vf : Station
  torque : Station
  rankR_eq : 0 < main.G.v
  main_E : Prop

def Archive.rankR (z : Archive) : ℝ := (z.E.r : ℝ)

namespace VF

def allowance (s : Slot) : HReal :=
  Q 4200 * ((1 + s.nu) * (s.mu + wickRatio) + s.self)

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
    (z.main.res s t).subImg ((z.main.X s).cut (o.Y s) u) =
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
      (-(z.main.curve.bundleD (z.main.vsecBundle x) ((z.main.Vsec x).cut (o.K x) u)).val / x)
      (Q 4200)

def lowCost (z : Archive) (s : Slot) (T : (z.main.X s).Flag) : HReal :=
  (z.main.curve.bundleHeight (z.main.slotBundle s 0 ⟨fun _ => 0, True⟩) T).val

def sectionCost (z : Archive) (x : HReal) (K : (z.main.Vsec x).Flag) : HReal :=
  (z.main.curve.bundleHeight (z.main.vsecBundle x) K).val

def highCost (z : Archive) (X : (z.main.X hiSlot).Flag) : HReal :=
  (z.main.curve.bundleHeight (z.main.slotBundle hiSlot 0 ⟨fun _ => 0, True⟩) X).val

def outlook (z : Archive) (s : Slot) (_X : (z.main.X hiSlot).Flag) (T : (z.main.X s).Flag) : HReal :=
  lowCost z s T + ((z.main.X s).nd T T).val ^ 2 / 2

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
  run : ∀ (z : Archive) (I : Obj) [Testable I] (X : I.El → (z.main.X hiSlot).Flag),
    ∃ o : I.El → Output z, ∀ i, Ready z (X i) → Produced z (X i) (o i)

namespace Forge

structure Sleet (z : Archive) (X : (z.main.X hiSlot).Flag) : Prop where
  ready : Ready z X
  on_wheel : (z.main.X hiSlot).fits X gS

structure Core (z : Archive) where
  out : Output z
  clean : Prop

structure Kindled (z : Archive) (X : (z.main.X hiSlot).Flag) (Z : Core z) : Prop where
  sleet : Sleet z X
  on_dial : (z.main.X hiSlot).box (Z.out.Y hiSlot) amplitude
  dawn : Dawn z Z.out
  height : ∀ {x : HReal}, Station.Wide x →
    AlmostLE (z.main.G.res mist.v).val (sectionCost z x (Z.out.K x)) (highCost z X)

structure Fired (z : Archive) (X : (z.main.X hiSlot).Flag) (Z : Core z) : Prop where
  kindled : Kindled z X Z
  forecast : ∀ {s : Slot}, Station.Low s → ∃ F, Forecast z X Z.out s F

class FireAPI : Prop where
  round_high : ∀ (z : Archive) (X : (z.main.X hiSlot).Flag),
    Ready z X → ∃ X' : (z.main.X hiSlot).Flag,
      highCost z X' ≤ highCost z X ∧ Sleet z X'
  lift_produced : ∀ (z : Archive) {X X' : (z.main.X hiSlot).Flag} {o : Output z},
    Ready z X → highCost z X' ≤ highCost z X → Produced z X' o → Produced z X o
  fire : ∀ (z : Archive) (I : Obj) [Testable I] (X : I.El → (z.main.X hiSlot).Flag),
    ∃ Z : I.El → Core z, ∀ i, Sleet z (X i) → Fired z (X i) (Z i)

def ForgeFiredAndProducer : Prop :=
  (∀ {z : Archive} {X : (z.main.X hiSlot).Flag} {Z : Core z},
    Fired z X Z → Produced z X Z.out) ∧
  Producer

end Forge

end VF

end Conjectures.Bsd.RcSqVfMega
