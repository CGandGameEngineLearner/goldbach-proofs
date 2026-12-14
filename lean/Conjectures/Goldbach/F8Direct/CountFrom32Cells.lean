import Conjectures.Goldbach.F8Direct.HorizontalFixedCorridor
import Conjectures.Goldbach.F8Direct.CountEndpoint

namespace F8Direct.CountBinding
noncomputable section

theorem count_1000_of_32_cells_and_endpoint
    (hcells : HorizontalFixedCorridor.MidpointCertificates)
    (hbox : 31/100 ≤ ApproxEndpoint.approximation.re ∧
      ApproxEndpoint.approximation.re ≤ 35/100 ∧
      39/100 ≤ ApproxEndpoint.approximation.im ∧
      ApproxEndpoint.approximation.im ≤ 43/100) :
    count 1000 = 1646 :=
  count_1000_of_endpoint_box (HorizontalFixedCorridor.top_positive hcells) hbox

end
end F8Direct.CountBinding
