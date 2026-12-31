import GaussianModel.RankTwo.FatPointMass.SectionDrop
import GaussianModel.RankTwo.FatPointMass.MultiplicityTower
import GaussianModel.RankTwo.FatPointMass.FatDiagonals.Main
import GaussianModel.RankTwo.FatPointMass.Volumes.Main
import GaussianModel.RankTwo.GenericSurface.Bases.Main

namespace RankTwoForms.Mass
open GaussianFoundations

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}

theorem HasClusters.hasMass (h : HasClusters S) : S.HasMass := (hasDrop h (hasTower S)).hasMass S.hasProducts

theorem HasClusters.hasColength (h : HasClusters S) : HasColength S := (hasDrop h (hasTower S)).hasColength S.hasProducts

theorem HasClusters.hasDiagonals (h : HasClusters S) : Descent.HasDiagonals S := S.hasDiagonals h.hasMass h.hasColength

end RankTwoForms.Mass
