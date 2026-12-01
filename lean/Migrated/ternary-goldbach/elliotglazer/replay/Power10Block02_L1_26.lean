import Power10Common
import Power10Block02_L0_26
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part6464 : Covered 3388997638 3393191942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6472 : Covered 3393191942 3397386246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6480 : Covered 3397386246 3401580550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6488 : Covered 3401580550 3405774854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6496 : Covered 3405774854 3409969158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6504 : Covered 3409969158 3414163462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6512 : Covered 3414163462 3418357766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6520 : Covered 3418357766 3422552070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
