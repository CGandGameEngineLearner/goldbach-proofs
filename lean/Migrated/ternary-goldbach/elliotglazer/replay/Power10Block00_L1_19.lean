import Power10Common
import Power10Block00_L0_19
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part1216 : Covered 637534214 641728518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1224 : Covered 641728518 645922822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1232 : Covered 645922822 650117126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1240 : Covered 650117126 654311430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1248 : Covered 654311430 658505734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1256 : Covered 658505734 662700038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1264 : Covered 662700038 666894342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1272 : Covered 666894342 671088646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
