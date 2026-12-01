import Power10Common
import Power10Block03_L0_13
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part8032 : Covered 4211081222 4215275526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8040 : Covered 4215275526 4219469830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8048 : Covered 4219469830 4223664134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8056 : Covered 4223664134 4227858438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8064 : Covered 4227858438 4232052742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8072 : Covered 4232052742 4236247046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8080 : Covered 4236247046 4240441350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8088 : Covered 4240441350 4244635654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
