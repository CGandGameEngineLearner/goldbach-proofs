import Power10Common
import Power10Block01_L0_36
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part4704 : Covered 2466250758 2470445062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4712 : Covered 2470445062 2474639366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4720 : Covered 2474639366 2478833670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4728 : Covered 2478833670 2483027974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4736 : Covered 2483027974 2487222278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4744 : Covered 2487222278 2491416582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4752 : Covered 2491416582 2495610886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4760 : Covered 2495610886 2499805190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
