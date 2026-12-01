import Power10Common
import Power10Block00_L0_15
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part960 : Covered 503316486 507510790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part968 : Covered 507510790 511705094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part976 : Covered 511705094 515899398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part984 : Covered 515899398 520093702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part992 : Covered 520093702 524288006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1000 : Covered 524288006 528482310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1008 : Covered 528482310 532676614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1016 : Covered 532676614 536870918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
