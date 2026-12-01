import Power10Common
import Power10Block05_L0_17
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part13088 : Covered 6861881350 6866075654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13096 : Covered 6866075654 6870269958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13104 : Covered 6870269958 6874464262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13112 : Covered 6874464262 6878658566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13120 : Covered 6878658566 6882852870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13128 : Covered 6882852870 6887047174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13136 : Covered 6887047174 6891241478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13144 : Covered 6891241478 6895435782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
