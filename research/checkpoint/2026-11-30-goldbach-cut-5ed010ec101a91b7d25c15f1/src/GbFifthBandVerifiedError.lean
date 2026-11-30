import GbFifthBandArcGeometry
import GbFifthBandQuadraticBridge
import Conjectures.Cuts.Cut0ba33ae8197f912fe03f63e3
import Conjectures.Cuts.Task0ac78d65246190a40ed2bdf5

namespace GoldbachFifthBandVerifiedError

open Finset Filter MeasureTheory Goldbach GoldbachTwistedMellin DeepThreeQuarters
open GoldbachInteriorAudit GoldbachInteriorAudit.FrozenArcs
open GoldbachFifthBandQuadraticBridge GoldbachUniformGapAllArcsQuadratic
open scoped Classical Interval

noncomputable def fullFifthBand (n : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, narrowLevel n < q ∧ q ≤ fifthEnd n ∧ 1 ≤ q ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ cellRadius n q}

noncomputable def ramanujanPole (n q a : ℕ) (t : ℝ) : ℂ :=
  GoldbachExplicitModeledMajor.ram q 1 / (q.totient : ℂ) *
    ∑ k ∈ range (n + 1), W7.phase ((k : ℝ) * (t - (a : ℝ) / q))

theorem ramanujanPole_eq_fullPole (n q a : ℕ) (t : ℝ) :
    ramanujanPole n q a t = PacketNarrowContour.fullPole n q (t - (a : ℝ) / q) := by
  simp only [ramanujanPole, GoldbachExplicitModeledMajor.ram_one_eq_moebius,
    PacketNarrowContour.fullPole, weightedSum, Complex.ofReal_one, one_mul, W7.phase]

noncomputable def fifthBandPieces (n : ℕ) (g : ℕ → ℕ → ℝ → ℂ) : ℂ :=
  ∑ q ∈ Ioc (narrowLevel n) (fifthEnd n), ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
    ∫ t in (a : ℝ) / q - cellRadius n q..(a : ℝ) / q + cellRadius n q, g q a t

noncomputable def primeFifthIntegral (n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (fullFifthBand n).indicator
    (fun t => (weightedSum n primeWeight t) ^ 2 * W7.phase (-(n : ℝ) * t)) t

noncomputable def poleFifthIntegral (n : ℕ) : ℂ :=
  fifthBandPieces n (fun q a t => (ramanujanPole n q a t) ^ 2 * W7.phase (-(n : ℝ) * t))

set_option maxHeartbeats 1200000 in
theorem fifthBand_error_of_uniformGap (hGap : uniformPrimitiveNonprincipalGap) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, Even n →
      |(primeFifthIntegral n).re - (poleFifthIntegral n).re| ≤ e * (n : ℝ) := by
  have hQuadratic (e : ℝ) (he : 0 < e) : ∃ N : ℕ, ∀ n ≥ N, Even n →
      |(fifthBandPieces n (fun q a t =>
        (weightedSum n primeWeight t - ramanujanPole n q a t) ^ 2 * W7.phase (-(n : ℝ) * t))).re| ≤
        e * (n : ℝ) := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_fifthBand_pole_square_small hGap he)
    refine ⟨N, fun n hn _ => (Complex.abs_re_le_norm _).trans ?_⟩
    simpa only [fifthBandPieces, ramanujanPole_eq_fullPole, poleSquare] using hN n hn
  exact Conjectures.Cuts.Cut0ba33ae8197f912fe03f63e3
    GoldbachFifthBandArcGeometry.arcs_decompose_fifth_band
    Conjectures.Cuts.Task0ac78d65246190a40ed2bdf5 hQuadratic

#print axioms fifthBand_error_of_uniformGap

end GoldbachFifthBandVerifiedError
