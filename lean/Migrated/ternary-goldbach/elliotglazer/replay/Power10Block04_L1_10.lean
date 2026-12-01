import Power10Common
import Power10Block04_L0_10
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part10240 : Covered 5368709126 5372903430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10248 : Covered 5372903430 5377097734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10256 : Covered 5377097734 5381292038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10264 : Covered 5381292038 5385486342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10272 : Covered 5385486342 5389680646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10280 : Covered 5389680646 5393874950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10288 : Covered 5393874950 5398069254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10296 : Covered 5398069254 5402263558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
