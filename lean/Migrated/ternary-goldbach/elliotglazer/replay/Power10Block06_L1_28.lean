import Power10Common
import Power10Block06_L0_28
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part16192 : Covered 8489271302 8493465606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16200 : Covered 8493465606 8497659910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16208 : Covered 8497659910 8501854214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16216 : Covered 8501854214 8506048518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16224 : Covered 8506048518 8510242822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16232 : Covered 8510242822 8514437126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16240 : Covered 8514437126 8518631430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16248 : Covered 8518631430 8522825734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
