import Power10Common
import Power10Block06_L0_36
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part16704 : Covered 8757706758 8761901062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16712 : Covered 8761901062 8766095366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16720 : Covered 8766095366 8770289670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16728 : Covered 8770289670 8774483974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16736 : Covered 8774483974 8778678278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16744 : Covered 8778678278 8782872582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16752 : Covered 8782872582 8787066886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16760 : Covered 8787066886 8791261190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
