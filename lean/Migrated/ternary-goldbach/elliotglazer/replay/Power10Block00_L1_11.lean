import Power10Common
import Power10Block00_L0_11
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part704 : Covered 369098758 373293062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part712 : Covered 373293062 377487366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part720 : Covered 377487366 381681670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part728 : Covered 381681670 385875974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part736 : Covered 385875974 390070278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part744 : Covered 390070278 394264582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part752 : Covered 394264582 398458886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part760 : Covered 398458886 402653190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
