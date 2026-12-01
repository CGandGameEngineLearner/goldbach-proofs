import Power10Common
import Power10Block07_L0_30
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part18720 : Covered 9814671366 9818865670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18728 : Covered 9818865670 9823059974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18736 : Covered 9823059974 9827254278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18744 : Covered 9827254278 9831448582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18752 : Covered 9831448582 9835642886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18760 : Covered 9835642886 9839837190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18768 : Covered 9839837190 9844031494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18776 : Covered 9844031494 9848225798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
