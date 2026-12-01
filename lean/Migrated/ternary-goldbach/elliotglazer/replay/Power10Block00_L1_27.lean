import Power10Common
import Power10Block00_L0_27
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part1728 : Covered 905969670 910163974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1736 : Covered 910163974 914358278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1744 : Covered 914358278 918552582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1752 : Covered 918552582 922746886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1760 : Covered 922746886 926941190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1768 : Covered 926941190 931135494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1776 : Covered 931135494 935329798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1784 : Covered 935329798 939524102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
