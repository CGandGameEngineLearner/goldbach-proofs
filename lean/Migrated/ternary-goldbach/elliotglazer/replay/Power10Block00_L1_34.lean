import Power10Common
import Power10Block00_L0_34
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part2176 : Covered 1140850694 1145044998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2184 : Covered 1145044998 1149239302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2192 : Covered 1149239302 1153433606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2200 : Covered 1153433606 1157627910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2208 : Covered 1157627910 1161822214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2216 : Covered 1161822214 1166016518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2224 : Covered 1166016518 1170210822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2232 : Covered 1170210822 1174405126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
