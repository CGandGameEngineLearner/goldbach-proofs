import Power10Common
import Power10Block00_L0_33
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part2112 : Covered 1107296262 1111490566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2120 : Covered 1111490566 1115684870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2128 : Covered 1115684870 1119879174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2136 : Covered 1119879174 1124073478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2144 : Covered 1124073478 1128267782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2152 : Covered 1128267782 1132462086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2160 : Covered 1132462086 1136656390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2168 : Covered 1136656390 1140850694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
