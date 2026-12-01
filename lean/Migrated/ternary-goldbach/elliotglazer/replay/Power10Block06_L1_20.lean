import Power10Common
import Power10Block06_L0_20
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part15680 : Covered 8220835846 8225030150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15688 : Covered 8225030150 8229224454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15696 : Covered 8229224454 8233418758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15704 : Covered 8233418758 8237613062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15712 : Covered 8237613062 8241807366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15720 : Covered 8241807366 8246001670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15728 : Covered 8246001670 8250195974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15736 : Covered 8250195974 8254390278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
