import Power10Common
import Power10Block00_L0_1
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part64 : Covered 33554438 37748742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows64
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part72 : Covered 37748742 41943046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows72
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part80 : Covered 41943046 46137350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows80
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part88 : Covered 46137350 50331654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows88
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part96 : Covered 50331654 54525958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows96
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part104 : Covered 54525958 58720262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part112 : Covered 58720262 62914566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part120 : Covered 62914566 67108870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
