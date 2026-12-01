import Power10Common
import Power10Block07_L0_2
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part16928 : Covered 8875147270 8879341574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16936 : Covered 8879341574 8883535878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16944 : Covered 8883535878 8887730182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16952 : Covered 8887730182 8891924486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16960 : Covered 8891924486 8896118790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16968 : Covered 8896118790 8900313094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16976 : Covered 8900313094 8904507398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16984 : Covered 8904507398 8908701702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
