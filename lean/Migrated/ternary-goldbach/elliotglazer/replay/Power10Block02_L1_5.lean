import Power10Common
import Power10Block02_L0_5
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part5120 : Covered 2684354566 2688548870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5128 : Covered 2688548870 2692743174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5136 : Covered 2692743174 2696937478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5144 : Covered 2696937478 2701131782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5152 : Covered 2701131782 2705326086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5160 : Covered 2705326086 2709520390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5168 : Covered 2709520390 2713714694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5176 : Covered 2713714694 2717908998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
