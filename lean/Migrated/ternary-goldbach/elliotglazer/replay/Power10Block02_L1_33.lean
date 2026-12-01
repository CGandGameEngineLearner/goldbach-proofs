import Power10Common
import Power10Block02_L0_33
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part6912 : Covered 3623878662 3628072966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6920 : Covered 3628072966 3632267270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6928 : Covered 3632267270 3636461574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6936 : Covered 3636461574 3640655878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6944 : Covered 3640655878 3644850182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6952 : Covered 3644850182 3649044486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6960 : Covered 3649044486 3653238790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6968 : Covered 3653238790 3657433094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
