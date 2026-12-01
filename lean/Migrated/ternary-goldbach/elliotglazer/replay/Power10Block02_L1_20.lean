import Power10Common
import Power10Block02_L0_20
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part6080 : Covered 3187671046 3191865350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6088 : Covered 3191865350 3196059654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6096 : Covered 3196059654 3200253958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6104 : Covered 3200253958 3204448262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6112 : Covered 3204448262 3208642566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6120 : Covered 3208642566 3212836870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6128 : Covered 3212836870 3217031174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6136 : Covered 3217031174 3221225478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
