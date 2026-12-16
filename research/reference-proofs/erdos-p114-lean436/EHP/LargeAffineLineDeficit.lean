module

public import EHP.LineDiameterNormalization
public import EHP.LargeLineCriticalValues

@[expose] public section

noncomputable section

open Polynomial Metric

namespace EHP

/-- Manuscript theorem `thm:line256`, for every affine target line.
Critical points and critical values can have arbitrary multiplicities. -/
theorem large_affine_line_deficit (F : ℂ[X]) (hF : F.Monic) (hn : 256≤F.natDegree)
    (hd : 0<diam (criticalValues F)) (w₀ u : ℂ) (hu : ‖u‖=1) :
    (4/5:ℝ)*(diam (criticalValues F)/2)^(F.natDegree:ℝ)⁻¹ < affineLineDeficit F w₀ u :=
  affine_line_deficit_of_normalized_diameter F hF (by omega) hd (4/5)
    (fun G hG hdeg hc hdiam => large_normalized_line_deficit G hG hc
      (by simpa only [hdeg] using hn) hdiam) w₀ u hu

end EHP
