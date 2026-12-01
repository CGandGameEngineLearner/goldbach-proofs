import Power10Common
import Power10Block02_L0_31
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part6784 : Covered 3556769798 3560964102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6792 : Covered 3560964102 3565158406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6800 : Covered 3565158406 3569352710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6808 : Covered 3569352710 3573547014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6816 : Covered 3573547014 3577741318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6824 : Covered 3577741318 3581935622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6832 : Covered 3581935622 3586129926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6840 : Covered 3586129926 3590324230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
