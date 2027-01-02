import Conjectures.EmberEdisonNumberTheory.FrontierKloostermanInterface.Goldbach.DoubleSieve7PublishedBound
import Conjectures.Goldbach.FrontierKloostermanModulatedSevenOver32.Assembly
import Conjectures.Goldbach.FrontierKloostermanModulatedSevenOver32.Diagonal
import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.WattMaass
import Functoriality.SmallRank.Assembly.MainTheorems.SelbergRamanujan

/-- Selberg removes the exceptional factor uniformly in the modulation parameter. -/
theorem WattDS.published_zero : Goldbach.DS7.PublishedKloostermanBoundWith 0 := by
  obtain ⟨K, hK, hflat⟩ := WattLocal.selberg_flat Maass.selberg
  exact WattDS.published_of_diagonal (WattDS.diagonal_bound hK hflat)

theorem Conjectures.Goldbach.FrontierKloostermanModulatedSevenOver32FromGln :
    Goldbach.DS7.PublishedKloostermanBoundWith (7 / 32) :=
  Goldbach.DS7.publishedKloostermanBound_mono (by norm_num : (0 : ℝ) ≤ 7 / 32)
    WattDS.published_zero
