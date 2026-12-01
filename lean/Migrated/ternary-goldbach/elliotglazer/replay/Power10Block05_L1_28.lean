import Power10Common
import Power10Block05_L0_28
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part13792 : Covered 7230980102 7235174406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13800 : Covered 7235174406 7239368710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13808 : Covered 7239368710 7243563014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13816 : Covered 7243563014 7247757318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13824 : Covered 7247757318 7251951622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13832 : Covered 7251951622 7256145926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13840 : Covered 7256145926 7260340230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13848 : Covered 7260340230 7264534534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
