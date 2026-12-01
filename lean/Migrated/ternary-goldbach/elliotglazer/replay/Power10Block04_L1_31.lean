import Power10Common
import Power10Block04_L0_31
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part11584 : Covered 6073352198 6077546502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11592 : Covered 6077546502 6081740806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11600 : Covered 6081740806 6085935110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11608 : Covered 6085935110 6090129414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11616 : Covered 6090129414 6094323718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11624 : Covered 6094323718 6098518022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11632 : Covered 6098518022 6102712326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11640 : Covered 6102712326 6106906630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
