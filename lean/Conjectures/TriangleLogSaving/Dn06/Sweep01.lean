import Conjectures.TriangleLogSaving.Dn06.Chunks

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw199931 (h : RowsOK allRows) : hits 199931 [3366551724] :=
  stripes_ok (errs := [(457143573,52015),(478136328,52279),(965967968,31004),(3219390269,166939),(3254178263,127902),(3392130653,30716),(740258108,541039),(1768103379,176),(2532839454,63078),(2563628828,63680),(2158980723,535218),(2407894818,36980),(2740979864,176),(3180628133,139),(3187625718,71720),(3338773554,602467)]) h (by decide) (by decide +kernel)

end JDN
end
