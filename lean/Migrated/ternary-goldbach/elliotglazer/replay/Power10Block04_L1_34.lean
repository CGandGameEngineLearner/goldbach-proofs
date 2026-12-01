import Power10Common
import Power10Block04_L0_34
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part11776 : Covered 6174015494 6178209798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11784 : Covered 6178209798 6182404102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11792 : Covered 6182404102 6186598406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11800 : Covered 6186598406 6190792710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11808 : Covered 6190792710 6194987014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11816 : Covered 6194987014 6199181318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11824 : Covered 6199181318 6203375622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11832 : Covered 6203375622 6207569926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
