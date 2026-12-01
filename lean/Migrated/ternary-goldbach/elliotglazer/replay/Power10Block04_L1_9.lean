import Power10Common
import Power10Block04_L0_9
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part10176 : Covered 5335154694 5339348998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10184 : Covered 5339348998 5343543302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10192 : Covered 5343543302 5347737606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10200 : Covered 5347737606 5351931910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10208 : Covered 5351931910 5356126214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10216 : Covered 5356126214 5360320518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10224 : Covered 5360320518 5364514822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10232 : Covered 5364514822 5368709126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
