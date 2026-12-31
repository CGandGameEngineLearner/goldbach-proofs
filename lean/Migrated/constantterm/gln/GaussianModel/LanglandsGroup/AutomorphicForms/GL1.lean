-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.LanglandsGroup.PrimeLabels.Main
import GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodesDefs

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers Filter
open GaussianFoundations.Ideles (Place primeClass)

variable {L : Lin} [World L] [Integers.Large L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {E : Type} [Field E] [NumberField E]
  {α : Place E → Multiset ℂ} {div : Place E → L.Div}

theorem hasClassFields_ground {τ : Maass.Scale} {W : Maass.AllFields τ L} (Γ : RayClassTheory.Ground W) (i : E →+* Motives.Qbar) :
    HasClassFields Γ.Θ (RayClassTheory.primeDiv W i) := ⟨Γ.factors i, Γ.hasNumberFields, fun _ => Γ.ideleCode i⟩

end LanglandsGroupTheory
