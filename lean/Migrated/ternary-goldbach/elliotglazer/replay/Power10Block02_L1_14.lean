import Power10Common
import Power10Block02_L0_14
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part5696 : Covered 2986344454 2990538758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5704 : Covered 2990538758 2994733062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5712 : Covered 2994733062 2998927366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5720 : Covered 2998927366 3003121670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5728 : Covered 3003121670 3007315974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5736 : Covered 3007315974 3011510278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5744 : Covered 3011510278 3015704582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5752 : Covered 3015704582 3019898886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
