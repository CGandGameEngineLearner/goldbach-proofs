import Power10Common
import Power10Block00_L0_17
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part1088 : Covered 570425350 574619654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1096 : Covered 574619654 578813958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1104 : Covered 578813958 583008262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1112 : Covered 583008262 587202566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1120 : Covered 587202566 591396870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1128 : Covered 591396870 595591174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1136 : Covered 595591174 599785478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1144 : Covered 599785478 603979782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
