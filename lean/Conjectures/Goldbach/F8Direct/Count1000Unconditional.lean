import Conjectures.Goldbach.F8Direct.CountFrom32Cells
import Conjectures.Goldbach.F8Direct.FixedEndpointCert
import Conjectures.Goldbach.F8Direct.FixedMidpointsAll

namespace F8Direct.CountBinding

theorem count_1000_unconditional : count 1000 = 1646 :=
  count_1000_of_32_cells_and_endpoint FixedMidpoints.midpoint_certificates FixedEndpoint.endpoint_box

end F8Direct.CountBinding
