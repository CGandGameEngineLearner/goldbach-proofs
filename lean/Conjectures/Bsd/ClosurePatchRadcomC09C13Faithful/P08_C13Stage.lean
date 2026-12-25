import Mathlib
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P07_C12Spectrum

/-!
Faithful `C13` Setup, PhaseV/Primed/PrimedAll, Mix.Copies, Translation, and `C13.Stage`
built DIRECTLY over `MegaC14C15.{Mix, Coh.Coords, Coh.RRegular, Coh.IsoSat, GaugeSpec,
HorizontalData, HorizontalAPI, BaseMultSpec, LitMult.Good, CurveGood}` and
`SeedEcTower.{Tower, Curve, Color}` — ZERO duplicate `Tower`/`Curve`/`Color`,
ZERO hollowed `LitMult.Good`/`CohRRegular`/`penGram`, handing off DIRECTLY to
`MegaC14C15.C15.Stage` with zero adapters!
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
`C07/D/Primed.lean`, `Mix/Copies.lean`, `C13/{Setup,Translation,Stage}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.PatchC09C13Faithful

open Filter Set Topology
open scoped Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 (GoodSet Box EvalTheory)
open Conjectures.Bsd.SeedC07 (QGroup Z Rotation PhaseRF)
open Conjectures.Bsd.SeedEcTower (Tower Curve Color)
open Conjectures.Bsd.TowerUnified (Pen Tests)
open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNIncl cohNuEta curveTr)
open Conjectures.Bsd.MegaC14C15
  (GaugeSpec HorizontalData HorizontalAPI BaseMultSpec CurveGood LitMult
   Mix hmatPD)

namespace C13

/-! ## 1. Faithful `Mix.Copies` (`Mix/Copies.lean`) -/

def LaneCopies {T : Tower} {W : Coh} {a : ℕ} (A : Mix.Lane a → Pen T W.C) : Prop :=
  ∀ ⦃l m : Mix.Lane a⦄, l.1 = m.1 → ∀ ⦃f : ℕ → ℕ⦄, (∀ j, f (Mix.mu l j) = Mix.mu m j) →
    ∃ e, (A l).IsoOn (C12.penRen (A m) (Mix.muSupp {l}) f) e {u | u.Width (Mix.muSupp {l})}

structure Copies {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a) : Prop where
  lanes : LaneCopies fun l => M.pen ⟨∅, {l}⟩

/-! ## 2. Faithful `C13.Setup` (`C13/Setup.lean`) -/

structure Setup (T : Tower) (D : Coh) [D.Here] {W : Coh} [W.Here]
    {Ps : GoodSet} [EvalTheory] {G : QGroup} (R : Rotation (W.evalBase Ps) G) : Prop where
  good {p} : p ∈ Ps → CurveGood T.E p
  aux {p} : p ∈ Ps → CurveGood Conjectures.Bsd.SeedEC.Curve.aux p
  full : G.Full
  haar : R.Haar
  trace : R.Trace (curveTr T.E)
  sat : MegaC14C15.Coh.IsoSat D D.place

/-! ## 3. Faithful `PhaseV.PrimedAll` over `MegaC14C15.Coh.{Coords, RRegular}` & `LitMult.Good` -/

structure Intensity (G : QGroup) where
  μ : MeasureTheory.Measure (Z G × ℝ)
  marginal : μ.map (fun x => (x.1.t, x.2)) =
    MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.Ici 0))

def hmatDP (A : SeedEcTower.HMat ℕ) (s : Finset ℕ) : Prop :=
  A.Width s ∧ ∀ i ∈ s, 0 < A.diagonal i

structure PhaseV (T : Tower) (W : Coh) [MegaC14C15.Coh.Coords W]
    (P : GoodSet) [MegaC14C15.Coh.RRegular W P] (G : QGroup) where
  V : Pen T (cohN W)
  phase : SeedEcTower.HMat ℕ → PhaseRF W P G
  proj : SeedEcTower.HMat ℕ → Box → ℝ → Set (Z G) → W.G.Arr
  intensity : Intensity G

structure PhaseVAxes (y : Finset ℕ) : Prop where
  nonempty : y.Nonempty
  mod : ∀ i ∈ y, i % 8 = 4

structure PhaseVPrimed [EvalTheory] {T : Tower} [T.CoreBridge]
    {W : Coh} [MegaC14C15.Coh.Coords W] {P : GoodSet} [MegaC14C15.Coh.RRegular W P]
    {G : QGroup} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E)
    (v : PhaseV T W P G) (ys : Finset ℕ) (K : ℝ)
    (R : Rotation (W.evalBase P) G) (Y : Tests T (cohN W)) : Prop where
  supp : v.V.supp = ys
  dom : v.V.dom = {A | hmatPD A ys}
  nonneg_K : 0 ≤ K
  phase_valid {A : SeedEcTower.HMat ℕ} : hmatDP A ys → (v.phase A).Valid
  ready {A : SeedEcTower.HMat ℕ} : hmatDP A ys → (v.phase A).Ready R
  horiz_good {A B : SeedEcTower.HMat ℕ} {m : LitMult T.E} {c : ℝ} :
    hmatPD A ys → hmatPD B ys → LitMult.Good gs (B - A) m c →
    W.Integral (hd.horiz A) ((W.place none).shift c (hd.horiz B)) (hd.act A B m)
  cal_gram {A : SeedEcTower.HMat ℕ} {i j : ℕ} {B : Box} {e l : ℝ} {m : Set (Z G)} :
    i ∈ ys → j ∉ ys → j % 8 = 0 → 0 ≤ e → B.band.nuHi ≤ l →
    hmatDP A (ys ∪ {j}) → MeasurableSet m →
    penGram (v.V.push (cohNIncl W)) (Y.push (cohNIncl W)) W.d A i j =
      ((∏ k ∈ ys.erase i, A.diagonal k) •
        ∫ x in (B.profile.piece m).hypo,
          (max (e - l * x.2) 0 / Real.exp x.1.t) • (Real.exp (x.1.t / 2) • (x.1.g : ℍ))
          ∂v.intensity.μ)

structure PrimedAll [EvalTheory] {T : Tower} [T.CoreBridge]
    {W : Coh} [MegaC14C15.Coh.Coords W] {P : GoodSet} [MegaC14C15.Coh.RRegular W P]
    {G : QGroup} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E)
    (Y : Tests T (cohN W)) (K : ℝ) (R : Rotation (W.evalBase P) G) : Prop where
  good : RadcomMegaC04C06.TestsGood Y
  primed ⦃ys : Finset ℕ⦄ : PhaseVAxes ys →
    ∃ v : PhaseV T W P G, PhaseVPrimed gs hd v ys K R Y

/-! ## 4. Faithful `C13.Translation` & `C13.Translate` (`C13/Translation.lean`) -/

namespace Translation

structure CostLE {W : Coh} [W.Here] (X : W.C.Ob) (U : W.G.Cut) (F : ℝ) : Prop where
  reg : W.Reg X U
  le : W.d X - W.deg X U ≤ F * W.r X

structure Bank (W : Coh) [MegaC14C15.Coh.Coords W] (P : GoodSet) (E : Curve) where
  R : W.C.RF
  σ : ℕ → Conjectures.Bsd.MegaC14C15.RFPacket W E

structure Bank.Vertical {W : Coh} [MegaC14C15.Coh.Coords W] {P : GoodSet} {E : Curve}
    (b : Bank W P E) (d : ℕ) (w : ℚ) : Prop where
  rf : b.R.IsRF P
  mult : b.R.ρ = (w : ℝ) ^ d

def Budget {T : Tower} {W : Coh} [MegaC14C15.Coh.Coords W] {a : ℕ}
    (gs : GaugeSpec T.E) (M : Mix T W a) (Zset : Finset ℕ) (A : ℚ) (S : W.C.Ob)
    (r F : ℝ) : Prop :=
  ∀ A' ∈ Set.Icc A (2 * A), ∀ e ∈ Set.Icc 0 r,
    let Q := A' • SeedEcTower.HMat.diagId Zset
    let X := M.obj ⟨Zset, ∅⟩ Q
    ∃ U : W.G.Cut, U ≤ (W.η.ob (X * S)).full ∧ CostLE (X * S) U F

structure Bank.Output {T : Tower} {W : Coh} [MegaC14C15.Coh.Coords W] {a : ℕ}
    {Ps : GoodSet} (gs : GaugeSpec T.E)
    (b : Bank W Ps T.E) (M : Mix T W a) (C : ℝ) (i : Fin a) {d : ℕ}
    (w : ℚ) (t : Fin d → ℚ) : Prop extends b.Vertical d w where
  pos_C : 1 ≤ C
  joint {p : Fin d → Mix.Post a} :
    (∀ j, (p j).lane.1 = i) → ∀ {A : ℚ}, 0 < A →
    ∀ {B : Box}, 0 < B.h →
      ∃ (e : ℝ) (U : W.G.Cut), e ∈ Set.Ioo (0.001 * (A : ℝ)) (0.001000001 * (A : ℝ)) ∧
        U ≤ (W.η.ob (b.R.S B B.mass * M.obj (Mix.frames p) (Mix.rays p t A))).full ∧
        CostLE (b.R.S B B.mass * M.obj (Mix.frames p) (Mix.rays p t A)) U (C * (A : ℝ))

def At {T : Tower} {W : Coh} [MegaC14C15.Coh.Coords W] {a : ℕ}
    (gs : GaugeSpec T.E) (M : Mix T W a) (Ps : GoodSet) (C : ℝ) : Prop :=
  ∀ (i : Fin a) {d : ℕ}, 0 < d → ∀ {w : ℚ}, 0 < w → ∀ (t : Fin d → ℚ),
    ∃ b : Bank W Ps T.E, b.Output gs M C i w t

end Translation

class Translate : Prop where
  translates {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [MegaC14C15.Coh.Coords W] [W.TorComplete] [W.Scaled]
    {Ps : GoodSet} [MegaC14C15.Coh.RRegular W Ps]
    {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (bm : BaseMultSpec T)
    (M : Mix T W a) [Mix.Core M gs hd bm] [Mix.Energy M] [Mix.Transfer M gs]
    (hcp : Copies M) :
    (∀ p ∈ Ps, CurveGood T.E p) →
    MegaC14C15.Coh.IsoSat W W.place →
    MegaC14C15.Mix.Translates gs M Ps

/-! ## 5. Auxiliary service classes & FULL `C13.Stage` (`C13/Stage.lean`) -/

class SeedService : Prop where
  exists_seed {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [MegaC14C15.Coh.Coords W] {a : ℕ}
    (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (bm : BaseMultSpec T) :
    ∃ A : Mix.Lane a → Pen T W.C, Mix.Seed A

class CopiesService : Prop where
  copies {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [MegaC14C15.Coh.Coords W] {a : ℕ}
    (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (bm : BaseMultSpec T)
    (M : Mix T W a) [Mix.Core M gs hd bm] : Copies M

/-- FULL `C13.Stage` verbatim (`C13/Stage.lean:18`) — directly produces `MegaC14C15.Mix T D n`
with `Core`, `Energy`, `Transfer`, `Copies`, and `Translates`, feeding `MegaC14C15.C15.Stage`
directly with ZERO adapters! -/
class Stage : Prop where
  exists_mix
    {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W D : Coh} [MegaC14C15.Coh.Coords W] [MegaC14C15.Coh.Coords D]
    [W.TorComplete] [D.TorComplete] [W.Scaled] [D.Scaled]
    {Ps : GoodSet} [MegaC14C15.Coh.RRegular W Ps] [MegaC14C15.Coh.RRegular D Ps]
    [EvalTheory] {G : QGroup}
    (gs : GaugeSpec T.E) (hd : HorizontalData D T.E) (hdW : HorizontalData W T.E)
    (bm : BaseMultSpec T)
    (i : W.Strong D) [MegaC14C15.Coh.MapCoords i.toMap]
    (Q : Tests T (cohN W))
    (R : Rotation (W.evalBase Ps) G) (K : ℝ)
    {n : ℕ} (S : C12.Spectrum T D n) (hsl : S.Laws) :
    Setup T D R →
    PrimedAll gs hdW Q K R →
    S.Calibrated ((Q.push (cohNIncl W)).push i.c) →
    S.Aligned i.toMap (fun F => F.Ready R) (fun F => F.Ready (R.push i)) →
    ∃ M : Mix T D n,
      Mix.Core M gs hd bm ∧ Mix.Energy M ∧ Mix.Transfer M gs ∧
      Copies M ∧ MegaC14C15.Mix.Translates gs M Ps

end C13

end Conjectures.Bsd.PatchC09C13Faithful
