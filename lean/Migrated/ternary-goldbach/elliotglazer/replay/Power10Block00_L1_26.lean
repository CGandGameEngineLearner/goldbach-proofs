import Power10Common
import Power10Block00_L0_26
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part1664 : Covered 872415238 876609542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1672 : Covered 876609542 880803846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1680 : Covered 880803846 884998150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1688 : Covered 884998150 889192454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1696 : Covered 889192454 893386758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1704 : Covered 893386758 897581062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1712 : Covered 897581062 901775366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1720 : Covered 901775366 905969670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
