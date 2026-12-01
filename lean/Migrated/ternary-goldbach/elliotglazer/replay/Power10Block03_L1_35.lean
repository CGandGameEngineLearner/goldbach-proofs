import Power10Common
import Power10Block03_L0_35
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part9440 : Covered 4949278726 4953473030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9448 : Covered 4953473030 4957667334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9456 : Covered 4957667334 4961861638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9464 : Covered 4961861638 4966055942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9472 : Covered 4966055942 4970250246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9480 : Covered 4970250246 4974444550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9488 : Covered 4974444550 4978638854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9496 : Covered 4978638854 4982833158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
