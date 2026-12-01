import Power10Common
import Power10Block05_L0_20
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part13280 : Covered 6962544646 6966738950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13288 : Covered 6966738950 6970933254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13296 : Covered 6970933254 6975127558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13304 : Covered 6975127558 6979321862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13312 : Covered 6979321862 6983516166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13320 : Covered 6983516166 6987710470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13328 : Covered 6987710470 6991904774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13336 : Covered 6991904774 6996099078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
