import Power10Common
import Power10Block01_L0_24
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part3936 : Covered 2063597574 2067791878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3944 : Covered 2067791878 2071986182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3952 : Covered 2071986182 2076180486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3960 : Covered 2076180486 2080374790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3968 : Covered 2080374790 2084569094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3976 : Covered 2084569094 2088763398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3984 : Covered 2088763398 2092957702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3992 : Covered 2092957702 2097152006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
