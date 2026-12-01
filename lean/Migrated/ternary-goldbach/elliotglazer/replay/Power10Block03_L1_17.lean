import Power10Common
import Power10Block03_L0_17
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part8288 : Covered 4345298950 4349493254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8296 : Covered 4349493254 4353687558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8304 : Covered 4353687558 4357881862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8312 : Covered 4357881862 4362076166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8320 : Covered 4362076166 4366270470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8328 : Covered 4366270470 4370464774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8336 : Covered 4370464774 4374659078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8344 : Covered 4374659078 4378853382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
