import Power10Common
import Power10Block07_L0_17
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part17888 : Covered 9378463750 9382658054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17896 : Covered 9382658054 9386852358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17904 : Covered 9386852358 9391046662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17912 : Covered 9391046662 9395240966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17920 : Covered 9395240966 9399435270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17928 : Covered 9399435270 9403629574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17936 : Covered 9403629574 9407823878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17944 : Covered 9407823878 9412018182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
