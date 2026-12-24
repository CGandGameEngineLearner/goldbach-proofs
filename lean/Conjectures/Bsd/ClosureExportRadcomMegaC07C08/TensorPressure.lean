import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.BaseExt

/-!
Faithful plain signature export for `TensorPressureTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
OAI/NumberTheory/BSD/RADCOM/Pressure/TensorTask.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC07C08

open MeasureTheory
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet

structure PFormula (W : Coh) (S A B : W.C.Ob) (f : W.G.Cut → W.G.Cut)
    {ι : Type*} [Fintype ι] (p : Pens ι W.G.Cut) : Prop where
  slope :
    ((W.D B).penalize (p.map f)).slope = W.slope S * ((W.D A).penalize p).slope
  whole (t : ℝ) :
    (W.D B).P (p.map f) t = ∫ z, (W.D A).P p (t + z) ∂(W.slope S).μ
  neutral (h : W.Neutral S) (t : ℝ) :
    (W.D B).P (p.map f) t = W.r S * (W.D A).P p t
  le (t u : ℝ) :
    (W.D B).P (p.map f) (t + u) ≤ W.r S * (W.D A).P p u + W.r A * (W.D S).H (-t)
  dev (t x : ℝ) :
    |(W.D B).P (p.map f) t - W.r S * (W.D A).P p (t + x)| ≤ W.r A * (W.slope S).dev x
  hard {X : W.G.Cut} (hx : X ≤ (W.η.ob A).full) (t : ℝ) :
    ((W.D B).restrict (· ≤ f X)).P (p.map f) t =
      ∫ z, ((W.D A).restrict (· ≤ X)).P p (t + z) ∂(W.slope S).μ
  hard_neutral (h : W.Neutral S) {X : W.G.Cut} (hx : X ≤ (W.η.ob A).full) (t : ℝ) :
    ((W.D B).restrict (· ≤ f X)).P (p.map f) t =
      W.r S * ((W.D A).restrict (· ≤ X)).P p t

structure CylinderFacts (W : Coh) (S A B : W.C.Ob) (f : W.G.Cut → W.G.Cut)
    (X : W.G.Cut) : Prop where
  pinCost (h : W.Neutral S) {t s : ℝ} (hts : 0 ≤ t + s) :
    (W.D B).pinCost (f X) t s = W.r S * (W.D A).pinCost X t s
  reg_iff (h : 0 < W.r S) : W.Reg B (f X) ↔ W.Reg A X
  cap (t : ℝ) :
    cohCap W B (f X) t = ∫ z, cohCap W A X (t + z) ∂(W.slope S).μ
  cap_neutral (h : W.Neutral S) (t : ℝ) :
    cohCap W B (f X) t = W.r S * cohCap W A X t

structure PCylinder (W : Coh) (S A B : W.C.Ob) (f : W.G.Cut → W.G.Cut) : Prop where
  formula_fin {n : ℕ} {p : Pens (Fin n) W.G.Cut} (hp : p.Nonneg)
    (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) : PFormula W S A B f p
  facts {X : W.G.Cut} (hx : X ≤ (W.η.ob A).full) : CylinderFacts W S A B f X

class TensorPressureTheory : Prop where
  full_mul {W : Coh} [W.Strict] [W.Metric] [W.TiltCompat] {S A : W.C.Ob}
    (hS : W.Bundle S) (hA : W.Bundle A) :
    PCylinder W S A (S * A) ((W.η.ob S).full * ·)
  mul_full {W : Coh} [W.Strict] [W.Metric] [W.TiltCompat] {A S : W.C.Ob}
    (hA : W.Bundle A) (hS : W.Bundle S) :
    PCylinder W S A (A * S) (· * (W.η.ob S).full)

end Conjectures.Bsd.RadcomMegaC07C08
