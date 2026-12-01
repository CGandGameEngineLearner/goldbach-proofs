import Power10Common
import Power10Block07_L0_23
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part18272 : Covered 9579790342 9583984646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18280 : Covered 9583984646 9588178950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18288 : Covered 9588178950 9592373254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18296 : Covered 9592373254 9596567558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18304 : Covered 9596567558 9600761862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18312 : Covered 9600761862 9604956166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18320 : Covered 9604956166 9609150470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18328 : Covered 9609150470 9613344774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
