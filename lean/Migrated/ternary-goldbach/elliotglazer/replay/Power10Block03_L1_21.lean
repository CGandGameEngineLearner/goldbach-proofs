import Power10Common
import Power10Block03_L0_21
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part8544 : Covered 4479516678 4483710982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8552 : Covered 4483710982 4487905286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8560 : Covered 4487905286 4492099590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8568 : Covered 4492099590 4496293894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8576 : Covered 4496293894 4500488198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8584 : Covered 4500488198 4504682502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8592 : Covered 4504682502 4508876806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8600 : Covered 4508876806 4513071110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
