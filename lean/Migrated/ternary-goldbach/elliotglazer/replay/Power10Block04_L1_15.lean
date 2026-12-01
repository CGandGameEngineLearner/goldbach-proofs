import Power10Common
import Power10Block04_L0_15
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part10560 : Covered 5536481286 5540675590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10568 : Covered 5540675590 5544869894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10576 : Covered 5544869894 5549064198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10584 : Covered 5549064198 5553258502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10592 : Covered 5553258502 5557452806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10600 : Covered 5557452806 5561647110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10608 : Covered 5561647110 5565841414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10616 : Covered 5565841414 5570035718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
