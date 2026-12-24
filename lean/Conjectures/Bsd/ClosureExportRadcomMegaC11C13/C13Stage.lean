import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC11c13
import Conjectures.Bsd.ClosureExportRadcomC09c10
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.BaseExt
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.Coords
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C08Ext
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C12Core
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C13Mix

/-!
Faithful pure-signature signatures for C13.Setup, Translation, C13.Translate, and C13.Stage.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
C13/Setup.lean, C13/Translation.lean, C13/Translate.lean, C13/Stage.lean, C13/Assembly.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC11C13.C13

open Filter Set Topology
open scoped Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 (GoodSet Box EvalTheory)
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08 (Profile CoreAction PadSupply)
open Conjectures.Bsd.SeedC10C13 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC11C13
open Conjectures.Bsd.RadcomMegaC11C13
open Conjectures.Bsd.RadcomMegaC11C13.C12
open Conjectures.Bsd.RadcomMegaC11C13.MixX

/-! ## 1. C13.Setup (`C13/Setup.lean`) -/

structure Setup {W : Coh} [W.Here] {Ps : GoodSet} [EvalTheory] {G : QGroup}
    (T : Tower) (D : Coh) [D.Here] (R : Rotation (W.evalBase Ps) G) : Prop where
  good {p : Nat.Primes} : p ∈ Ps → 5 ≤ p.val ∧ ¬ (p.val : ℤ) ∣ 4 * T.E.a ^ 3 + 27 * T.E.b ^ 2
  aux {p : Nat.Primes} : p ∈ Ps → 5 ≤ p.val ∧ ¬ (p.val : ℤ) ∣ 4 * Curve.aux.a ^ 3 + 27 * Curve.aux.b ^ 2
  full : G.Full
  haar : R.Haar
  trace : ∃ a : Nat.Primes → ℤ, R.Trace a
  sat : IsoSat D D.place

/-! ## 2. Translation (`C13/Translation.lean`) -/

namespace Translation

structure CostLE {W : Coh} (X : W.C.Ob) (U : W.G.Cut) (F : ℝ) : Prop where
  reg : W.Reg X U
  le : W.d X - W.deg X U ≤ F * W.r X

structure Bank (W : Coh) (E : Curve) where
  R : W.C.RF
  cutOf : ℕ → Box → ℝ → ℝ → W.G.Cut

structure Bank.Vertical {W : Coh} {E : Curve} [Zonal W]
    (b : Bank W E) (Ps : GoodSet) (d : ℕ) (w : ℚ) : Prop where
  rf : b.R.IsRF Ps
  mult : b.R.ρ = (w : ℝ) ^ d
  cheap {j : ℕ} : j < d → ∀ (B : Box) (u : ℝ),
    Tendsto (fun t =>
      let D := B.translate t
      W.d (b.R.S D D.mass) - W.deg (b.R.S D D.mass) (b.cutOf j D D.mass u)) atBot (𝓝 0)

def PostsOK {a d : ℕ} (p : Fin d → Post a) (i : Fin a) : Prop :=
  (∀ j, (p j).lane.1 = i) ∧ Pairwise (fun j k => (p j).fr.Apart (p k).fr)

def framesOfPosts {a d : ℕ} (p : Fin d → Post a) : Frame a :=
  Finset.univ.sup fun j => (p j).fr

def At {T : Tower} {W : Coh} {a : ℕ} [Zonal W]
    (M : MixX.Mix T W a) (Ps : GoodSet) (C : ℝ) : Prop :=
  ∀ (i : Fin a) {d : ℕ}, 0 < d → ∀ {w : ℚ}, 0 < w → ∀ (t : Fin d → ℚ),
    ∃ b : Bank W T.E, b.Vertical Ps d w ∧
      ∀ {p : Fin d → Post a}, PostsOK p i → ∀ {A : ℚ}, 0 < A →
        ∀ {B : Box}, 0 < B.h → B.h ≤ B.ell → B.nuLo = (A : ℝ) →
          ∃ e ∈ Set.Ioo (0.001 * (A : ℝ)) (0.001000001 * (A : ℝ)),
            CostLE (b.R.S B B.mass * MixX.obj M (framesOfPosts p) (A • HMat.diagId (framesOfPosts p).mark))
              (b.cutOf 0 B B.mass e)
              (C * (A : ℝ))

end Translation

class Translates {W : Coh} {T : Tower} {a : ℕ} [Zonal W]
    (M : MixX.Mix T W a) (Ps : GoodSet) : Prop where
  exists_at : ∃ C : ℝ, 1 ≤ C ∧ Translation.At M Ps C

/-! ## 3. C13.Translate (`C13/Translate.lean`) -/

class Translate : Prop where
  translates
    {T : Tower} [T.Laws] [TowerLevels T] [TowerBridge T]
    {W D : Coh} [CohCoords W] [CohCoords D]
    [W.TorComplete] [D.TorComplete] [W.Scaled] [D.Scaled]
    {Ps : GoodSet} [CohRRegular W Ps] [CohRRegular D Ps]
    [EvalTheory] {G : QGroup} [HorizontalAPI]
    (i : W.Strong D) [i.toMap.Here] [MapCoords i.toMap] (Q : CohTests T W.C)
    (R : Rotation (W.evalBase Ps) G) (K : ℝ)
    {n : ℕ} (M : MixX.Mix T D n) [Core M] [Energy M] [Transfer M] :
    Setup T D R →
    PhaseV.PrimedAll Q K R →
    MixX.Calibrated M (Q.push i.c) →
    MixX.Aligned M i.toMap (fun F => F.Ready R) (fun F => F.Ready (R.push i)) →
    Translates M Ps

/-! ## 4. C13.Stage (`C13/Stage.lean`) -/

class Stage : Prop where
  exists_mix
    {T : Tower} [T.Laws] [TowerLevels T] [TowerBridge T]
    {W D : Coh} [CohCoords W] [CohCoords D]
    [W.TorComplete] [D.TorComplete] [W.Scaled] [D.Scaled]
    {Ps : GoodSet} [CohRRegular W Ps] [CohRRegular D Ps]
    [EvalTheory] {G : QGroup} [HorizontalAPI]
    (i : W.Strong D) [i.toMap.Here] [MapCoords i.toMap] (Q : CohTests T W.C)
    (R : Rotation (W.evalBase Ps) G) (K : ℝ)
    {n : ℕ} (S : Spectrum T D n) [SpectrumLaws S] :
    Setup T D R →
    PhaseV.PrimedAll Q K R →
    SpectrumCalibrated S (Q.push i.c) →
    C12.Aligned S i.toMap (fun F => F.Ready R) (fun F => F.Ready (R.push i)) →
    ∃ M : MixX.Mix T D n, Core M ∧ Energy M ∧ Transfer M ∧ Copies M ∧ Translates M Ps

end Conjectures.Bsd.RadcomMegaC11C13.C13
