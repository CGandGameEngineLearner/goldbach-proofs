import Power10Common
import Power10Block02_L0_13
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part5632 : Covered 2952790022 2956984326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5640 : Covered 2956984326 2961178630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5648 : Covered 2961178630 2965372934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5656 : Covered 2965372934 2969567238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5664 : Covered 2969567238 2973761542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5672 : Covered 2973761542 2977955846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5680 : Covered 2977955846 2982150150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5688 : Covered 2982150150 2986344454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
