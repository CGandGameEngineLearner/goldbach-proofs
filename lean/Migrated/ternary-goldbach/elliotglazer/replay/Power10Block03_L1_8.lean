import Power10Common
import Power10Block03_L0_8
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part7712 : Covered 4043309062 4047503366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7720 : Covered 4047503366 4051697670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7728 : Covered 4051697670 4055891974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7736 : Covered 4055891974 4060086278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7744 : Covered 4060086278 4064280582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7752 : Covered 4064280582 4068474886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7760 : Covered 4068474886 4072669190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7768 : Covered 4072669190 4076863494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
