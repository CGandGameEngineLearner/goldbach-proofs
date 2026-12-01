import Power10Common
import Power10Block03_L0_20
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part8480 : Covered 4445962246 4450156550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8488 : Covered 4450156550 4454350854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8496 : Covered 4454350854 4458545158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8504 : Covered 4458545158 4462739462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8512 : Covered 4462739462 4466933766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8520 : Covered 4466933766 4471128070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8528 : Covered 4471128070 4475322374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8536 : Covered 4475322374 4479516678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
