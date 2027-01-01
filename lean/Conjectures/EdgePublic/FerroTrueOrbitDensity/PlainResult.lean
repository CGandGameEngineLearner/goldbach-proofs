import Conjectures.EdgePublic.FerroTrueOrbitDensity.PlainCompare
import Conjectures.EdgePublic.FerroTrueOrbitDensity.SlotTensor

noncomputable section
namespace FTOD.Axis
open NormedSpace

/-- Compare each permutation trace before taking any thermal average. -/
theorem plainComparison : PlainComparison := by
  intro l B σ p k d hp hk _
  obtain ⟨M,hw,hd,hn⟩ := slot_tensor B p k d hp hk
  exact trace_contract_le σ (TailField.profile B p (k*(1+d^2)))
    (exp (k • (blockZ B + d • blockX B)) * exp (p • spinM (X l))) M hw hd hn

end FTOD.Axis
