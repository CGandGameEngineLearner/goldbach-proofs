import Power10Common
import Power10Block06_L0_31
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part16384 : Covered 8589934598 8594128902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16392 : Covered 8594128902 8598323206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16400 : Covered 8598323206 8602517510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16408 : Covered 8602517510 8606711814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16416 : Covered 8606711814 8610906118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16424 : Covered 8610906118 8615100422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16432 : Covered 8615100422 8619294726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16440 : Covered 8619294726 8623489030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
