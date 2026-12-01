import Power10Common
import Power10Block01_L0_28
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part4192 : Covered 2197815302 2202009606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4200 : Covered 2202009606 2206203910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4208 : Covered 2206203910 2210398214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4216 : Covered 2210398214 2214592518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4224 : Covered 2214592518 2218786822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4232 : Covered 2218786822 2222981126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4240 : Covered 2222981126 2227175430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4248 : Covered 2227175430 2231369734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
