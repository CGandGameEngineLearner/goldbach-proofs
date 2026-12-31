-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.PolynomialValues.LowMembers
import GaussianModel.Foundations.Motives.ClassicalTheorems.IntervalWeights

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Values GaussianFoundations.Flag
open Integers (placesOver PrimePlace primesIn window)
open Rules (mass)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {w : ℕ} {h ℓ δ δ' H b s : ℝ}

theorem Background.Sees.mono {S : Background C w} {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ l m} (k : S.Sees ξ δ α l m) (le : δ ≤ δ') (small : δ' ≤ 1 / 2) :
    S.Sees ξ δ' α l m := by
  have ⟨p, μ⟩ := And.intro k.pos k.probe.mass_pos
  have e : δ ^ 2 ≤ δ' ^ 2 := by gcongr
  have e' : δ ^ 2 * w ≤ δ' ^ 2 * w := by gcongr
  exact ⟨p.trans_le le, ⟨k.probe.1, by nlinarith, μ, fun q => Icc_subset_Icc_right (by linarith) (k.probe.pos_mem q), fun g z => (k.probe.thin g z).trans e,
    k.probe.energy_le.trans (by gcongr)⟩, k.avg, k.isMark, k.load.trans e', fun g z => (k.thin g z).trans e',
    fun g => (k.crosses g).imp fun _ c => ⟨c.1, c.2.1.trans e', c.2.2⟩⟩

variable [Averages L]

variable [Averages.Quotients L] [PrimeWeights]

end GaussianFoundations.Motives
