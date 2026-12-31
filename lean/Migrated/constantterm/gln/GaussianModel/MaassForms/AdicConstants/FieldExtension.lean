-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.AdicConstants.Kernel
import GaussianModel.MaassForms.AdicConstants.LargeMatrices.Extension

noncomputable section
namespace Maass.Adic
open GaussianFoundations GaussianFoundations.Galois

variable {σ : Scale} {E : Type} [NontriviallyNormedField E] {ι : σ → Type} {k k' : Lin} [Tensor k] [Tensor k'] (𝒜 : Adic σ E k) (R : Chart ι) (j : SitedFieldEmbedding k k')

def map : Adic σ E k' := ⟨𝒜.toMatrices.map j, fun R _ h => by simp [𝒜.act_null R h]⟩

variable [∀ i, Fintype (ι i)] [Complete k] [Complete k']

end Maass.Adic
