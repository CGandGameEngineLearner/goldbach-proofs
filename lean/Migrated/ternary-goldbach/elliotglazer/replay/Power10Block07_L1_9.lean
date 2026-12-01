import Power10Common
import Power10Block07_L0_9
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part17376 : Covered 9110028294 9114222598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17384 : Covered 9114222598 9118416902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17392 : Covered 9118416902 9122611206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17400 : Covered 9122611206 9126805510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17408 : Covered 9126805510 9130999814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17416 : Covered 9130999814 9135194118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17424 : Covered 9135194118 9139388422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17432 : Covered 9139388422 9143582726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
