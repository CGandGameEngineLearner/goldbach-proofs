import Power10Common
import Power10Block02_L0_16
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part5824 : Covered 3053453318 3057647622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5832 : Covered 3057647622 3061841926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5840 : Covered 3061841926 3066036230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5848 : Covered 3066036230 3070230534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5856 : Covered 3070230534 3074424838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5864 : Covered 3074424838 3078619142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5872 : Covered 3078619142 3082813446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5880 : Covered 3082813446 3087007750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
