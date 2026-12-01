import Power10Common
import Power10Block00_L0_28
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part1792 : Covered 939524102 943718406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1800 : Covered 943718406 947912710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1808 : Covered 947912710 952107014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1816 : Covered 952107014 956301318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1824 : Covered 956301318 960495622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1832 : Covered 960495622 964689926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1840 : Covered 964689926 968884230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1848 : Covered 968884230 973078534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
