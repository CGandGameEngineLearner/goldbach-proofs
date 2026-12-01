import Power10Common
import Power10Block05_L0_37
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part14368 : Covered 7532969990 7537164294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14376 : Covered 7537164294 7541358598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14384 : Covered 7541358598 7545552902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14392 : Covered 7545552902 7549747206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end SmallGoldbach.Power10
