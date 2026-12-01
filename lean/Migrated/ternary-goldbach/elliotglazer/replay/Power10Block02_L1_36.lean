import Power10Common
import Power10Block02_L0_36
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part7104 : Covered 3724541958 3728736262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7112 : Covered 3728736262 3732930566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7120 : Covered 3732930566 3737124870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7128 : Covered 3737124870 3741319174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7136 : Covered 3741319174 3745513478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7144 : Covered 3745513478 3749707782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7152 : Covered 3749707782 3753902086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7160 : Covered 3753902086 3758096390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
