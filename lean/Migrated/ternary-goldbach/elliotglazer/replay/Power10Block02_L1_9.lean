import Power10Common
import Power10Block02_L0_9
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part5376 : Covered 2818572294 2822766598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5384 : Covered 2822766598 2826960902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5392 : Covered 2826960902 2831155206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5400 : Covered 2831155206 2835349510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5408 : Covered 2835349510 2839543814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5416 : Covered 2839543814 2843738118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5424 : Covered 2843738118 2847932422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5432 : Covered 2847932422 2852126726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
