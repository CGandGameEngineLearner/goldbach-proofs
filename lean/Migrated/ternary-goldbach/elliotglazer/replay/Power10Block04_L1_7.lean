import Power10Common
import Power10Block04_L0_7
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part10048 : Covered 5268045830 5272240134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10056 : Covered 5272240134 5276434438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10064 : Covered 5276434438 5280628742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10072 : Covered 5280628742 5284823046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10080 : Covered 5284823046 5289017350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10088 : Covered 5289017350 5293211654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10096 : Covered 5293211654 5297405958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10104 : Covered 5297405958 5301600262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
