import Power10Common
import Power10Block00_L0_32
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part2048 : Covered 1073741830 1077936134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2056 : Covered 1077936134 1082130438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2064 : Covered 1082130438 1086324742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2072 : Covered 1086324742 1090519046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2080 : Covered 1090519046 1094713350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2088 : Covered 1094713350 1098907654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2096 : Covered 1098907654 1103101958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2104 : Covered 1103101958 1107296262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
