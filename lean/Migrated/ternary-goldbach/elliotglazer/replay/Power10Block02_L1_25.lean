import Power10Common
import Power10Block02_L0_25
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part6400 : Covered 3355443206 3359637510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6408 : Covered 3359637510 3363831814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6416 : Covered 3363831814 3368026118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6424 : Covered 3368026118 3372220422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6432 : Covered 3372220422 3376414726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6440 : Covered 3376414726 3380609030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6448 : Covered 3380609030 3384803334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6456 : Covered 3384803334 3388997638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
