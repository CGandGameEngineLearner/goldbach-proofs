import GaussianModel.RankTwo.MainComponent.Local.Main
import GaussianModel.RankTwo.MainComponent.RaisingExponents.Main
import GaussianModel.RankTwo.MainComponent.Curve.Main
import GaussianModel.RankTwo.MainComponent.Pencil.Main
import GaussianModel.RankTwo.MainComponent.Diagonal.Main
import GaussianModel.RankTwo.MainComponent.Lines.Main

namespace RankTwoForms.Component
open GaussianFoundations Maass

theorem claims {K : Lin} [Tensor K] [ValuedField K] {P I : Type} (𝓢 : Surface K P) (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] :
    Rows 𝓢 𝒰 ∧ OppositeSectionBounds 𝓢 𝒰 ∧ Maximum 𝓢 𝒰 ∧ Curve 𝓢 𝒰 ∧ Lines 𝓢 𝒰 ∧ Exact 𝓢 𝒰 := by and_intros <;> infer_instance

end RankTwoForms.Component
