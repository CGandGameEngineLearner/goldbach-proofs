import Power10Common
import Power10Block01_L0_21
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part3744 : Covered 1962934278 1967128582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3752 : Covered 1967128582 1971322886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3760 : Covered 1971322886 1975517190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3768 : Covered 1975517190 1979711494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3776 : Covered 1979711494 1983905798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3784 : Covered 1983905798 1988100102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3792 : Covered 1988100102 1992294406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3800 : Covered 1992294406 1996488710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
