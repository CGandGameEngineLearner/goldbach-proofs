-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Categories.RescaledCodes.Codes
import GaussianModel.Foundations.Categories.RescaledCodes.Kernels
import GaussianModel.Foundations.Assembly.RiemannHypothesis

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Statement Bridge
variable {Z : Flow} {F : Family Z}

theorem Family.le_height {L : Lin} [World L] {P} {τ : Twists F.C P} {δ} {φ : Chart L F.W} (r : Realizes τ δ φ) :
    (∃ c > 0, ∀ z X, Bdl X → dist X (φ (auxiliaryTransform (F.A z))) < c → c * Z.exp z ≤ ht X) →
      ∃ c > 0, ∀ z X, IsSubbundle X → distance X (F.A z) < c → c * Z.exp z ≤ Statement.height X :=
  .imp fun _ h => ⟨h.1, fun z X x l => by
    simpa only [r.ht_eq (subbundle_iff.1 x), size_ofSubobject] using! h.2 z _ (r.bdl (auxiliaryTransform X)) (by rwa [dist_chart_ofSubobject])⟩

variable (hc : CompletionsExist)
include hc

end GaussianFoundations.Cat
