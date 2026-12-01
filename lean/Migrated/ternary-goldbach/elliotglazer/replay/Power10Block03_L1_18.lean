import Power10Common
import Power10Block03_L0_18
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part8352 : Covered 4378853382 4383047686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8360 : Covered 4383047686 4387241990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8368 : Covered 4387241990 4391436294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8376 : Covered 4391436294 4395630598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8384 : Covered 4395630598 4399824902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8392 : Covered 4399824902 4404019206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8400 : Covered 4404019206 4408213510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8408 : Covered 4408213510 4412407814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
