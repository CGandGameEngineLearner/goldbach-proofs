import Power10Common
import Power10Block06_L0_30
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part16320 : Covered 8556380166 8560574470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16328 : Covered 8560574470 8564768774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16336 : Covered 8564768774 8568963078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16344 : Covered 8568963078 8573157382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16352 : Covered 8573157382 8577351686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16360 : Covered 8577351686 8581545990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16368 : Covered 8581545990 8585740294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16376 : Covered 8585740294 8589934598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
