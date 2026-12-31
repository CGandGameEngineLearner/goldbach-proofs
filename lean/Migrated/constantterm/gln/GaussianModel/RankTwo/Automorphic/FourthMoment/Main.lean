import GaussianModel.RankTwo.Automorphic.FourthMoment.MassGrowth
import GaussianModel.RankTwo.Automorphic.FourthMoment.EulerFactors
import GaussianModel.RankTwo.Automorphic.FourthMoment.LargeModuli
import GaussianModel.RankTwo.Automorphic.FourthMoment.SmallModuliShort
import GaussianModel.RankTwo.Automorphic.FourthMoment.Mellin.Main
import GaussianModel.RankTwo.Automorphic.FourthMoment.Resolution.Main
import GaussianModel.RankTwo.Automorphic.FourthMoment.LargeSieve.Main

namespace Automorphic
open Fourth

instance hasFourth [HasCubic] [HasSaving] : HasFourth := hasFourth_of fun F _ _ f => by
  filter_upwards [HasCubic.out f, moment_adjoint f, removable f] with S ⟨c⟩ m r
  obtain ⟨g, w⟩ := exists_weight c m
  exact Switch.mass_le_pow w fun _ n => ⟨long w (exists_resolution r n) (sieve F), short w (exists_resolution r n)⟩

end Automorphic
