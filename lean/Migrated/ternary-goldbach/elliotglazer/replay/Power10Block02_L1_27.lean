import Power10Common
import Power10Block02_L0_27
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part6528 : Covered 3422552070 3426746374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6536 : Covered 3426746374 3430940678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6544 : Covered 3430940678 3435134982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6552 : Covered 3435134982 3439329286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6560 : Covered 3439329286 3443523590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6568 : Covered 3443523590 3447717894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6576 : Covered 3447717894 3451912198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6584 : Covered 3451912198 3456106502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
