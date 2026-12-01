import Power10Common
import Power10Block05_L0_22
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part13408 : Covered 7029653510 7033847814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13416 : Covered 7033847814 7038042118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13424 : Covered 7038042118 7042236422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13432 : Covered 7042236422 7046430726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13440 : Covered 7046430726 7050625030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13448 : Covered 7050625030 7054819334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13456 : Covered 7054819334 7059013638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13464 : Covered 7059013638 7063207942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
