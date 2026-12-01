import Power10Common
import Power10Block07_L0_22
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part18208 : Covered 9546235910 9550430214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18216 : Covered 9550430214 9554624518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18224 : Covered 9554624518 9558818822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18232 : Covered 9558818822 9563013126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18240 : Covered 9563013126 9567207430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18248 : Covered 9567207430 9571401734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18256 : Covered 9571401734 9575596038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18264 : Covered 9575596038 9579790342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
