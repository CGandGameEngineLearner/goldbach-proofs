import Power10Common
import Power10Block04_L0_8
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part10112 : Covered 5301600262 5305794566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10120 : Covered 5305794566 5309988870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10128 : Covered 5309988870 5314183174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10136 : Covered 5314183174 5318377478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10144 : Covered 5318377478 5322571782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10152 : Covered 5322571782 5326766086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10160 : Covered 5326766086 5330960390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10168 : Covered 5330960390 5335154694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
