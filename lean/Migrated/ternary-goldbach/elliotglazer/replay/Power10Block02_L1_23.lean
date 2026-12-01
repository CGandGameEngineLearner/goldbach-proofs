import Power10Common
import Power10Block02_L0_23
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part6272 : Covered 3288334342 3292528646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6280 : Covered 3292528646 3296722950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6288 : Covered 3296722950 3300917254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6296 : Covered 3300917254 3305111558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6304 : Covered 3305111558 3309305862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6312 : Covered 3309305862 3313500166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6320 : Covered 3313500166 3317694470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6328 : Covered 3317694470 3321888774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
