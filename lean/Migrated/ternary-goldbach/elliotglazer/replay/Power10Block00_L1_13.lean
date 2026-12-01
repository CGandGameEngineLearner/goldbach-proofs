import Power10Common
import Power10Block00_L0_13
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part832 : Covered 436207622 440401926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part840 : Covered 440401926 444596230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part848 : Covered 444596230 448790534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part856 : Covered 448790534 452984838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part864 : Covered 452984838 457179142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part872 : Covered 457179142 461373446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part880 : Covered 461373446 465567750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part888 : Covered 465567750 469762054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
