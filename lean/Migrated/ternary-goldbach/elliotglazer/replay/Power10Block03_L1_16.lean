import Power10Common
import Power10Block03_L0_16
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part8224 : Covered 4311744518 4315938822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8232 : Covered 4315938822 4320133126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8240 : Covered 4320133126 4324327430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8248 : Covered 4324327430 4328521734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8256 : Covered 4328521734 4332716038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8264 : Covered 4332716038 4336910342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8272 : Covered 4336910342 4341104646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8280 : Covered 4341104646 4345298950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
