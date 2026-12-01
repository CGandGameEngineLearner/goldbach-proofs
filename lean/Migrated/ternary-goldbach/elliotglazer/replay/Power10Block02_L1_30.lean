import Power10Common
import Power10Block02_L0_30
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part6720 : Covered 3523215366 3527409670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6728 : Covered 3527409670 3531603974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6736 : Covered 3531603974 3535798278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6744 : Covered 3535798278 3539992582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6752 : Covered 3539992582 3544186886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6760 : Covered 3544186886 3548381190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6768 : Covered 3548381190 3552575494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6776 : Covered 3552575494 3556769798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
