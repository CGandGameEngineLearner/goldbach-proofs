import Power10Common
import Power10Block05_L0_10
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part12640 : Covered 6627000326 6631194630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12648 : Covered 6631194630 6635388934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12656 : Covered 6635388934 6639583238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12664 : Covered 6639583238 6643777542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12672 : Covered 6643777542 6647971846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12680 : Covered 6647971846 6652166150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12688 : Covered 6652166150 6656360454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12696 : Covered 6656360454 6660554758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
