import Power10Common
import Power10Block04_L0_1
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part9664 : Covered 5066719238 5070913542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9672 : Covered 5070913542 5075107846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9680 : Covered 5075107846 5079302150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9688 : Covered 5079302150 5083496454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9696 : Covered 5083496454 5087690758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9704 : Covered 5087690758 5091885062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9712 : Covered 5091885062 5096079366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9720 : Covered 5096079366 5100273670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
