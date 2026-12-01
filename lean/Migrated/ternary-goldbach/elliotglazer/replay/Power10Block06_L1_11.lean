import Power10Common
import Power10Block06_L0_11
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part15104 : Covered 7918845958 7923040262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15112 : Covered 7923040262 7927234566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15120 : Covered 7927234566 7931428870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15128 : Covered 7931428870 7935623174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15136 : Covered 7935623174 7939817478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15144 : Covered 7939817478 7944011782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15152 : Covered 7944011782 7948206086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15160 : Covered 7948206086 7952400390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
