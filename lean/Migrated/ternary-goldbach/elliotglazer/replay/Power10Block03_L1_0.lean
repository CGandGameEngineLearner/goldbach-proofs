import Power10Common
import Power10Block03_L0_0
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part7200 : Covered 3774873606 3779067910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7208 : Covered 3779067910 3783262214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7216 : Covered 3783262214 3787456518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7224 : Covered 3787456518 3791650822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7232 : Covered 3791650822 3795845126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7240 : Covered 3795845126 3800039430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7248 : Covered 3800039430 3804233734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7256 : Covered 3804233734 3808428038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
