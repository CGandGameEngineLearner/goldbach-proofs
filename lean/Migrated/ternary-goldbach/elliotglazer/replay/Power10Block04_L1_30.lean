import Power10Common
import Power10Block04_L0_30
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part11520 : Covered 6039797766 6043992070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11528 : Covered 6043992070 6048186374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11536 : Covered 6048186374 6052380678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11544 : Covered 6052380678 6056574982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11552 : Covered 6056574982 6060769286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11560 : Covered 6060769286 6064963590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11568 : Covered 6064963590 6069157894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11576 : Covered 6069157894 6073352198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
