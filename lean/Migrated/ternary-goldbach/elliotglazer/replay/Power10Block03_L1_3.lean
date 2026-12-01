import Power10Common
import Power10Block03_L0_3
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part7392 : Covered 3875536902 3879731206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7400 : Covered 3879731206 3883925510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7408 : Covered 3883925510 3888119814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7416 : Covered 3888119814 3892314118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7424 : Covered 3892314118 3896508422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7432 : Covered 3896508422 3900702726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7440 : Covered 3900702726 3904897030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7448 : Covered 3904897030 3909091334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
