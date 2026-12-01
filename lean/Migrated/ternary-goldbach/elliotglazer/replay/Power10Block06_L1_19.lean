import Power10Common
import Power10Block06_L0_19
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part15616 : Covered 8187281414 8191475718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15624 : Covered 8191475718 8195670022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15632 : Covered 8195670022 8199864326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15640 : Covered 8199864326 8204058630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15648 : Covered 8204058630 8208252934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15656 : Covered 8208252934 8212447238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15664 : Covered 8212447238 8216641542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15672 : Covered 8216641542 8220835846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
