import Power10Common
import Power10Block05_L0_36
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part14304 : Covered 7499415558 7503609862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14312 : Covered 7503609862 7507804166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14320 : Covered 7507804166 7511998470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14328 : Covered 7511998470 7516192774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14336 : Covered 7516192774 7520387078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14344 : Covered 7520387078 7524581382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14352 : Covered 7524581382 7528775686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14360 : Covered 7528775686 7532969990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
