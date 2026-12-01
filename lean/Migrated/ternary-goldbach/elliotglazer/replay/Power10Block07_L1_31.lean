import Power10Common
import Power10Block07_L0_31
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part18784 : Covered 9848225798 9852420102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18792 : Covered 9852420102 9856614406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18800 : Covered 9856614406 9860808710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18808 : Covered 9860808710 9865003014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18816 : Covered 9865003014 9869197318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18824 : Covered 9869197318 9873391622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18832 : Covered 9873391622 9877585926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18840 : Covered 9877585926 9881780230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
