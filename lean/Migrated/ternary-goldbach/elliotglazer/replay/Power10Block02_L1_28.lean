import Power10Common
import Power10Block02_L0_28
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part6592 : Covered 3456106502 3460300806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6600 : Covered 3460300806 3464495110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6608 : Covered 3464495110 3468689414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6616 : Covered 3468689414 3472883718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6624 : Covered 3472883718 3477078022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6632 : Covered 3477078022 3481272326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6640 : Covered 3481272326 3485466630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6648 : Covered 3485466630 3489660934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
