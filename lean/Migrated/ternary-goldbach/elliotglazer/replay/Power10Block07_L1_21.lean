import Power10Common
import Power10Block07_L0_21
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part18144 : Covered 9512681478 9516875782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18152 : Covered 9516875782 9521070086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18160 : Covered 9521070086 9525264390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18168 : Covered 9525264390 9529458694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18176 : Covered 9529458694 9533652998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18184 : Covered 9533652998 9537847302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18192 : Covered 9537847302 9542041606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18200 : Covered 9542041606 9546235910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
