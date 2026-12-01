import Power10Common
import Power10Block07_L0_25
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part18400 : Covered 9646899206 9651093510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18408 : Covered 9651093510 9655287814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18416 : Covered 9655287814 9659482118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18424 : Covered 9659482118 9663676422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18432 : Covered 9663676422 9667870726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18440 : Covered 9667870726 9672065030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18448 : Covered 9672065030 9676259334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18456 : Covered 9676259334 9680453638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
