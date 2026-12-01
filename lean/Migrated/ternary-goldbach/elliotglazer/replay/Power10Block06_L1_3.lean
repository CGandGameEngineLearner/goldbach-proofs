import Power10Common
import Power10Block06_L0_3
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part14592 : Covered 7650410502 7654604806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14600 : Covered 7654604806 7658799110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14608 : Covered 7658799110 7662993414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14616 : Covered 7662993414 7667187718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14624 : Covered 7667187718 7671382022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14632 : Covered 7671382022 7675576326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14640 : Covered 7675576326 7679770630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14648 : Covered 7679770630 7683964934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
