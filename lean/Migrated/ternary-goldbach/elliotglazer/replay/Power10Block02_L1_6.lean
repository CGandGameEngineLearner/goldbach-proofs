import Power10Common
import Power10Block02_L0_6
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part5184 : Covered 2717908998 2722103302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5192 : Covered 2722103302 2726297606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5200 : Covered 2726297606 2730491910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5208 : Covered 2730491910 2734686214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5216 : Covered 2734686214 2738880518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5224 : Covered 2738880518 2743074822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5232 : Covered 2743074822 2747269126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5240 : Covered 2747269126 2751463430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
