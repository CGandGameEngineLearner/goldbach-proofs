import Power10Common
import Power10Block02_L0_19
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part6016 : Covered 3154116614 3158310918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6024 : Covered 3158310918 3162505222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6032 : Covered 3162505222 3166699526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6040 : Covered 3166699526 3170893830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6048 : Covered 3170893830 3175088134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6056 : Covered 3175088134 3179282438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6064 : Covered 3179282438 3183476742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6072 : Covered 3183476742 3187671046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
