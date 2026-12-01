import Power10Common
import Power10Block03_L0_37
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part9568 : Covered 5016387590 5020581894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9576 : Covered 5020581894 5024776198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9584 : Covered 5024776198 5028970502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9592 : Covered 5028970502 5033164806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end SmallGoldbach.Power10
