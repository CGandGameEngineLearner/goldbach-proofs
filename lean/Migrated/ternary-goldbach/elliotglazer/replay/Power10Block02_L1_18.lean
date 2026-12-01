import Power10Common
import Power10Block02_L0_18
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part5952 : Covered 3120562182 3124756486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5960 : Covered 3124756486 3128950790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5968 : Covered 3128950790 3133145094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5976 : Covered 3133145094 3137339398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5984 : Covered 3137339398 3141533702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5992 : Covered 3141533702 3145728006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6000 : Covered 3145728006 3149922310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6008 : Covered 3149922310 3154116614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
