import Power10Common
import Power10Block04_L0_32
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part11648 : Covered 6106906630 6111100934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11656 : Covered 6111100934 6115295238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11664 : Covered 6115295238 6119489542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11672 : Covered 6119489542 6123683846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11680 : Covered 6123683846 6127878150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11688 : Covered 6127878150 6132072454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11696 : Covered 6132072454 6136266758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11704 : Covered 6136266758 6140461062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
