import Power10Common
import Power10Block05_L0_8
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part12512 : Covered 6559891462 6564085766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12520 : Covered 6564085766 6568280070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12528 : Covered 6568280070 6572474374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12536 : Covered 6572474374 6576668678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12544 : Covered 6576668678 6580862982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12552 : Covered 6580862982 6585057286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12560 : Covered 6585057286 6589251590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12568 : Covered 6589251590 6593445894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
