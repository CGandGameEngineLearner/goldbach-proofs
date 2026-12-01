import Power10Common
import Power10Block02_L0_17
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part5888 : Covered 3087007750 3091202054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5896 : Covered 3091202054 3095396358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5904 : Covered 3095396358 3099590662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5912 : Covered 3099590662 3103784966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5920 : Covered 3103784966 3107979270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5928 : Covered 3107979270 3112173574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5936 : Covered 3112173574 3116367878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5944 : Covered 3116367878 3120562182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
