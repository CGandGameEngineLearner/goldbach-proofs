import Power10Common
import Power10Block07_L0_24
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part18336 : Covered 9613344774 9617539078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18344 : Covered 9617539078 9621733382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18352 : Covered 9621733382 9625927686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18360 : Covered 9625927686 9630121990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18368 : Covered 9630121990 9634316294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18376 : Covered 9634316294 9638510598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18384 : Covered 9638510598 9642704902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18392 : Covered 9642704902 9646899206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
