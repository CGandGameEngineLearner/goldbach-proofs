import Power10Common
import Power10Block02_L0_2
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part4928 : Covered 2583691270 2587885574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4936 : Covered 2587885574 2592079878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4944 : Covered 2592079878 2596274182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4952 : Covered 2596274182 2600468486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4960 : Covered 2600468486 2604662790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4968 : Covered 2604662790 2608857094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4976 : Covered 2608857094 2613051398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4984 : Covered 2613051398 2617245702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
