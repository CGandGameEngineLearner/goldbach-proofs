import Power10Common
import Power10Block04_L0_20
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part10880 : Covered 5704253446 5708447750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10888 : Covered 5708447750 5712642054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10896 : Covered 5712642054 5716836358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10904 : Covered 5716836358 5721030662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10912 : Covered 5721030662 5725224966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10920 : Covered 5725224966 5729419270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10928 : Covered 5729419270 5733613574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10936 : Covered 5733613574 5737807878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
