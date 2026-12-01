import Power10Common
import Power10Block06_L0_2
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part14528 : Covered 7616856070 7621050374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14536 : Covered 7621050374 7625244678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14544 : Covered 7625244678 7629438982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14552 : Covered 7629438982 7633633286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14560 : Covered 7633633286 7637827590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14568 : Covered 7637827590 7642021894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14576 : Covered 7642021894 7646216198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14584 : Covered 7646216198 7650410502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
