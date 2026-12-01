import Power10Common
import Power10Block04_L0_14
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part10496 : Covered 5502926854 5507121158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10504 : Covered 5507121158 5511315462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10512 : Covered 5511315462 5515509766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10520 : Covered 5515509766 5519704070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10528 : Covered 5519704070 5523898374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10536 : Covered 5523898374 5528092678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10544 : Covered 5528092678 5532286982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10552 : Covered 5532286982 5536481286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
