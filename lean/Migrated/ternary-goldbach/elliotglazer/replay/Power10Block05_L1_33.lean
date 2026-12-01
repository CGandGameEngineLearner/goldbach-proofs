import Power10Common
import Power10Block05_L0_33
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part14112 : Covered 7398752262 7402946566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14120 : Covered 7402946566 7407140870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14128 : Covered 7407140870 7411335174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14136 : Covered 7411335174 7415529478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14144 : Covered 7415529478 7419723782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14152 : Covered 7419723782 7423918086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14160 : Covered 7423918086 7428112390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14168 : Covered 7428112390 7432306694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
