import Power10Common
import Power10Block00_L0_16
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part1024 : Covered 536870918 541065222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1032 : Covered 541065222 545259526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1040 : Covered 545259526 549453830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1048 : Covered 549453830 553648134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1056 : Covered 553648134 557842438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1064 : Covered 557842438 562036742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1072 : Covered 562036742 566231046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1080 : Covered 566231046 570425350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
