import Power10Common
import Power10Block07_L0_6
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part17184 : Covered 9009364998 9013559302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17192 : Covered 9013559302 9017753606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17200 : Covered 9017753606 9021947910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17208 : Covered 9021947910 9026142214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17216 : Covered 9026142214 9030336518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17224 : Covered 9030336518 9034530822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17232 : Covered 9034530822 9038725126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17240 : Covered 9038725126 9042919430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
