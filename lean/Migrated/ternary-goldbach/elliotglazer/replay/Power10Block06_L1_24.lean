import Power10Common
import Power10Block06_L0_24
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part15936 : Covered 8355053574 8359247878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15944 : Covered 8359247878 8363442182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15952 : Covered 8363442182 8367636486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15960 : Covered 8367636486 8371830790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15968 : Covered 8371830790 8376025094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15976 : Covered 8376025094 8380219398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15984 : Covered 8380219398 8384413702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15992 : Covered 8384413702 8388608006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
