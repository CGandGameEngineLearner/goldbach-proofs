-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Planes.Main
import GaussianModel.RankTwo.GenericSurface.Main
import GaussianModel.RankTwo.Square.Main
import GaussianModel.RankTwo.Points.Main
import GaussianModel.RankTwo.Points.Consequences
import GaussianModel.RankTwo.Descent.Main
import GaussianModel.RankTwo.Multipliers.Main
import GaussianModel.RankTwo.BaseField.OverIntegers
import GaussianModel.RankTwo.Lattices.RandomPoints
import GaussianModel.RankTwo.Lattices.NeighbourEquidistribution
import GaussianModel.RankTwo.Lattices.HorocycleMeans
import GaussianModel.RankTwo.Lattices.GroupGenerators
import GaussianModel.RankTwo.Lattices.ShortIntegerMatrices
import GaussianModel.RankTwo.Lattices.Mertens
import GaussianModel.RankTwo.Lattices.SmallPrimeSplitting.Main
import GaussianModel.RankTwo.Congruence.Defs
import GaussianModel.RankTwo.SecondReduction.TwoPrimes.GenericPlaces.GenericSurface

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers Maass Planes Arithmetic Filter

structure Stage where
  τ : Scale
  (L Ω : Lin)
  [world : World L]
  [large : Integers.Large L]
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  W : AllFields τ L
  Θ : Integers.Theta L
  [isOver : Nonempty Θ.Over]
  Q : Square Θ
  Y : Coordinate W
  S : GenericSurface Ω
  R : S.Realises Y
  swaps : Q.Swaps
  same (p) : Θ.primes.div p = W.primes.div p
  moves : Y.Faithful
  finite : Y.sites.Finite
  part : IsPart (⊤ : Galois.SubField Ω)

attribute [instance] Stage.world Stage.large Stage.tensor Stage.complete Stage.isOver

namespace Stage
variable (X : Stage)

theorem hasMass : X.S.HasMass := Points.Main.hasMass X.R X.Q X.same X.moves

def Near : Prop := ∀ 𝒦 t d φ, Tendsto t atTop atTop → Arithmetic.Depths t d → Descent.IsType φ → Nonempty (NearSide X.R (Points.Canonical X.R) X.Q 𝒦 φ t d)

def Far : Prop := ∀ 𝒦 φ, Congruence.HasFarSide X.R X.Θ X.Q 𝒦 φ

end Stage
end RankTwoForms
