import Power10Common
import Power10Block03_L0_19
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part8416 : Covered 4412407814 4416602118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8424 : Covered 4416602118 4420796422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8432 : Covered 4420796422 4424990726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8440 : Covered 4424990726 4429185030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8448 : Covered 4429185030 4433379334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8456 : Covered 4433379334 4437573638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8464 : Covered 4437573638 4441767942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8472 : Covered 4441767942 4445962246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
