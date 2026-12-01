import Power10Common
import Power10Block06_L0_37
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part16768 : Covered 8791261190 8795455494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16776 : Covered 8795455494 8799649798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16784 : Covered 8799649798 8803844102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16792 : Covered 8803844102 8808038406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end SmallGoldbach.Power10
