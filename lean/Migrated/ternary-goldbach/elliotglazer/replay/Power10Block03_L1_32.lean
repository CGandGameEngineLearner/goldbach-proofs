import Power10Common
import Power10Block03_L0_32
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part9248 : Covered 4848615430 4852809734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9256 : Covered 4852809734 4857004038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9264 : Covered 4857004038 4861198342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9272 : Covered 4861198342 4865392646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9280 : Covered 4865392646 4869586950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9288 : Covered 4869586950 4873781254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9296 : Covered 4873781254 4877975558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9304 : Covered 4877975558 4882169862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
