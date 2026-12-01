import Power10Common
import Power10Block03_L0_22
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part8608 : Covered 4513071110 4517265414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8616 : Covered 4517265414 4521459718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8624 : Covered 4521459718 4525654022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8632 : Covered 4525654022 4529848326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8640 : Covered 4529848326 4534042630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8648 : Covered 4534042630 4538236934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8656 : Covered 4538236934 4542431238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8664 : Covered 4542431238 4546625542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
