import Power10Common
import Power10Block04_L0_16
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part10624 : Covered 5570035718 5574230022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10632 : Covered 5574230022 5578424326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10640 : Covered 5578424326 5582618630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10648 : Covered 5582618630 5586812934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10656 : Covered 5586812934 5591007238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10664 : Covered 5591007238 5595201542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10672 : Covered 5595201542 5599395846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10680 : Covered 5599395846 5603590150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
