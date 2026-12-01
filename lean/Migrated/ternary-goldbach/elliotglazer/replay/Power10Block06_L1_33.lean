import Power10Common
import Power10Block06_L0_33
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part16512 : Covered 8657043462 8661237766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16520 : Covered 8661237766 8665432070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16528 : Covered 8665432070 8669626374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16536 : Covered 8669626374 8673820678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16544 : Covered 8673820678 8678014982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16552 : Covered 8678014982 8682209286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16560 : Covered 8682209286 8686403590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16568 : Covered 8686403590 8690597894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
