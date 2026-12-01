import Power10Common
import Power10Block04_L0_36
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part11904 : Covered 6241124358 6245318662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11912 : Covered 6245318662 6249512966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11920 : Covered 6249512966 6253707270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11928 : Covered 6253707270 6257901574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11936 : Covered 6257901574 6262095878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11944 : Covered 6262095878 6266290182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11952 : Covered 6266290182 6270484486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11960 : Covered 6270484486 6274678790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
