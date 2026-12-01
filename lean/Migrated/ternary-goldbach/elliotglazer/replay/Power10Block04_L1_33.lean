import Power10Common
import Power10Block04_L0_33
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part11712 : Covered 6140461062 6144655366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11720 : Covered 6144655366 6148849670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11728 : Covered 6148849670 6153043974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11736 : Covered 6153043974 6157238278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11744 : Covered 6157238278 6161432582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11752 : Covered 6161432582 6165626886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11760 : Covered 6165626886 6169821190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11768 : Covered 6169821190 6174015494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
