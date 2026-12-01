import Power10Common
import Power10Block06_L0_35
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part16640 : Covered 8724152326 8728346630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16648 : Covered 8728346630 8732540934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16656 : Covered 8732540934 8736735238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16664 : Covered 8736735238 8740929542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16672 : Covered 8740929542 8745123846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16680 : Covered 8745123846 8749318150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16688 : Covered 8749318150 8753512454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16696 : Covered 8753512454 8757706758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
