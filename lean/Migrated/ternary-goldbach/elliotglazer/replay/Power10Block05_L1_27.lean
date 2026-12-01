import Power10Common
import Power10Block05_L0_27
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part13728 : Covered 7197425670 7201619974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13736 : Covered 7201619974 7205814278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13744 : Covered 7205814278 7210008582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13752 : Covered 7210008582 7214202886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13760 : Covered 7214202886 7218397190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13768 : Covered 7218397190 7222591494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13776 : Covered 7222591494 7226785798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13784 : Covered 7226785798 7230980102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
