import Power10Common
import Power10Block01_L0_31
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part4384 : Covered 2298478598 2302672902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4392 : Covered 2302672902 2306867206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4400 : Covered 2306867206 2311061510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4408 : Covered 2311061510 2315255814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4416 : Covered 2315255814 2319450118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4424 : Covered 2319450118 2323644422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4432 : Covered 2323644422 2327838726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4440 : Covered 2327838726 2332033030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
