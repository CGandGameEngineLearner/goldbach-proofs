import Power10Common
import Power10Block05_L0_26
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part13664 : Covered 7163871238 7168065542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13672 : Covered 7168065542 7172259846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13680 : Covered 7172259846 7176454150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13688 : Covered 7176454150 7180648454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13696 : Covered 7180648454 7184842758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13704 : Covered 7184842758 7189037062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13712 : Covered 7189037062 7193231366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13720 : Covered 7193231366 7197425670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
