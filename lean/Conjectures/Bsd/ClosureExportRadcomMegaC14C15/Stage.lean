import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.ConesTranslation
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.ReturnsGoal

/-!
Faithful signature-only mirror of C15/Stage.lean, C14/SimultaneousReturns.lean,
C15/Propagation.lean, C15/Support.lean, and C15/Endpoint/Independence.lean
using Book2Keep.Bookable2 (non-vacuous perm_par fix)
(openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.MegaC14C15

open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.Book2Keep (Bookable2)

namespace C15

/-- Additional stage hypotheses matching C15/Stage.lean verbatim with Bookable2. -/
structure Final (T : Tower) (W : Coh) [W.Here] (Ps : GoodSet) (a : ℕ) : Prop where
  pos : 0 < a
  sat : Coh.IsoSat W W.place
  book : Bookable2 W
  scalars : Nonempty (W.Linear ℂ)
  good {p} : p ∈ Ps → CurveGood T.E p
  good_aux {p} : p ∈ Ps → CurveGood (Conjectures.Bsd.SeedEC.Curve.aux) p

/-- Full faithful C15.Stage theorem class matching C15/Stage.lean verbatim. -/
class Stage : Prop where
  points {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [Coh.Coords W] [W.TorComplete] [W.Scaled]
      (Ps : GoodSet) [Coh.RRegular W Ps]
      {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (bm : BaseMultSpec T)
      (M : Mix T W a) [Mix.Core M gs hd bm] [Mix.Energy M]
      [Mix.Transfer M gs] [Mix.Translates gs M Ps] :
    Final T W Ps a →
      ∃ P : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0

end C15

namespace Mix

/-- Simultaneous returns theorem class (C14/SimultaneousReturns.lean). -/
class ReturnsThm : Prop where
  simultaneous {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [Coh.Coords W] [W.TorComplete] [W.Scaled]
      {Ps : GoodSet} [Coh.RRegular W Ps]
      {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (bm : BaseMultSpec T)
      (M : Mix T W a) [Core M gs hd bm] [Energy M] [Transfer M gs]
      [Translates gs M Ps] [Restores M]
      (cfg : C15.Final T W Ps a)
      {p : Nat.Primes} (hp : p ∈ Ps) (C : ℝ)
      (post : Fin a → Post a) (dir : ∀ i, (post i).lane.1 = i) :
    ∃ R > C, ∃ c : Fin a → ℤ, ∀ i,
      C * R < (c i : ℝ) ^ 2 ∧ M.Returns gs (W.place (some p)) R (c i) (post i)

/-- Propagation theorem class (C15/Propagation.lean). -/
class PropagationThm : Prop where
  propagates {T : Tower} {W : Coh} {a : ℕ} [T.Laws] [Coh.Zonal W]
      (gs : GaugeSpec T.E) (M : Mix T W a)
      [Laws M] [Action M gs] [Energy M] [Transfer M gs] [Restores M] :
    M.Propagates gs

/-- Comparison theorem class (C15/Support.lean). -/
class ComparisonThm : Prop where
  comparison {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [Coh.Coords W] [W.TorComplete] [W.Scaled]
      (Ps : GoodSet) [Coh.RRegular W Ps]
      {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (bm : BaseMultSpec T)
      (M : Mix T W a) [Core M gs hd bm] [Energy M] [Transfer M gs] [Translates gs M Ps] :
    C15.Final T W Ps a →
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ p ∈ Ps, ∀ (c : ℚ) {l h : Post a}, l.Twin h →
      M.Comparable gs (W.place (some p)) R c l h

/-- Support theorem class (C15/Support.lean). -/
class SupportThm : Prop where
  support {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [Coh.Coords W] [W.TorComplete] [W.Scaled]
      (Ps : GoodSet) [Coh.RRegular W Ps]
      {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (bm : BaseMultSpec T)
      (M : Mix T W a) [Core M gs hd bm] [Energy M] [Transfer M gs] [Translates gs M Ps]
      {v : W.Place} {R : ℝ} {c : ℚ} {f k l h : Post a} :
    C15.Final T W Ps a → 0 < R → l.Apart h →
    M.Comparable gs v R c l h →
    M.Propagated gs v R c f k l h →
    M.SupportedAt gs f R c

/-- Linear independence theorem class (C15/Endpoint/Independence.lean). -/
class Independence : Prop where
  independent {T : Tower} {W : Coh} {a : ℕ}
      [T.Laws] [T.Levels] [T.Bridge] [Coh.Coords W]
      (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (bm : BaseMultSpec T)
      (M : Mix T W a) [Core M gs hd bm] [Energy M] [Transfer M gs] :
    0 < a → M.Supported gs →
      ∃ P : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0

end Mix

end Conjectures.Bsd.MegaC14C15
