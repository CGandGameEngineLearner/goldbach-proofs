import Power10Common
import Power10Block00_L0_10
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part640 : Covered 335544326 339738630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part648 : Covered 339738630 343932934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part656 : Covered 343932934 348127238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part664 : Covered 348127238 352321542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part672 : Covered 352321542 356515846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part680 : Covered 356515846 360710150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part688 : Covered 360710150 364904454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part696 : Covered 364904454 369098758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
