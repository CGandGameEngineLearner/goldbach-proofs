import Power10Common
import Power10Block03_L0_6
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part7584 : Covered 3976200198 3980394502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7592 : Covered 3980394502 3984588806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7600 : Covered 3984588806 3988783110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7608 : Covered 3988783110 3992977414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7616 : Covered 3992977414 3997171718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7624 : Covered 3997171718 4001366022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7632 : Covered 4001366022 4005560326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7640 : Covered 4005560326 4009754630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
