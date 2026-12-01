import Power10Common
import Power10Block05_L0_19
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part13216 : Covered 6928990214 6933184518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13224 : Covered 6933184518 6937378822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13232 : Covered 6937378822 6941573126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13240 : Covered 6941573126 6945767430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13248 : Covered 6945767430 6949961734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13256 : Covered 6949961734 6954156038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13264 : Covered 6954156038 6958350342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13272 : Covered 6958350342 6962544646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
