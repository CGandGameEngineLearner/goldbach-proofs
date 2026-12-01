import Power10Common
import Power10Block06_L0_32
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part16448 : Covered 8623489030 8627683334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16456 : Covered 8627683334 8631877638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16464 : Covered 8631877638 8636071942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16472 : Covered 8636071942 8640266246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16480 : Covered 8640266246 8644460550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16488 : Covered 8644460550 8648654854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16496 : Covered 8648654854 8652849158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16504 : Covered 8652849158 8657043462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
