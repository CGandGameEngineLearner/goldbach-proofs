import Power10Common
import Power10Block00_L0_3
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part192 : Covered 100663302 104857606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part200 : Covered 104857606 109051910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part208 : Covered 109051910 113246214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part216 : Covered 113246214 117440518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part224 : Covered 117440518 121634822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part232 : Covered 121634822 125829126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part240 : Covered 125829126 130023430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part248 : Covered 130023430 134217734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
