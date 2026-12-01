import Power10Common
import Power10Block05_L0_21
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part13344 : Covered 6996099078 7000293382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13352 : Covered 7000293382 7004487686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13360 : Covered 7004487686 7008681990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13368 : Covered 7008681990 7012876294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13376 : Covered 7012876294 7017070598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13384 : Covered 7017070598 7021264902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13392 : Covered 7021264902 7025459206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13400 : Covered 7025459206 7029653510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
