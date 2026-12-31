-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.FiniteCovers.InfinitePlace.LocalMap
import GaussianModel.FiniteCovers.Assembly.CuspForms
import GaussianModel.FiniteCovers.Diffusion.Covers
import GaussianModel.FiniteCovers.Statement.GaloisEigenvalues
import GaussianModel.Foundations.SlidingFunctions.Systems.Ideals
import GaussianModel.FiniteCovers.CuspForms.Classical.ClassicalAdelicCorrespondence

namespace FiniteCoverTheory.Main
open Statement

theorem coversHaveVanishingQuadraticPart : NoCoverHasDiffusion := covers_have_vanishing_quadratic_part

end FiniteCoverTheory.Main
