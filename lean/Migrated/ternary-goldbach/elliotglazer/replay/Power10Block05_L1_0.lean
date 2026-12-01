import Power10Common
import Power10Block05_L0_0
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part12000 : Covered 6291456006 6295650310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12008 : Covered 6295650310 6299844614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12016 : Covered 6299844614 6304038918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12024 : Covered 6304038918 6308233222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12032 : Covered 6308233222 6312427526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12040 : Covered 6312427526 6316621830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12048 : Covered 6316621830 6320816134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12056 : Covered 6320816134 6325010438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
