import Power10Common
import Power10Block00_L0_2
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part128 : Covered 67108870 71303174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part136 : Covered 71303174 75497478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part144 : Covered 75497478 79691782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part152 : Covered 79691782 83886086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part160 : Covered 83886086 88080390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part168 : Covered 88080390 92274694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part176 : Covered 92274694 96468998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part184 : Covered 96468998 100663302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
