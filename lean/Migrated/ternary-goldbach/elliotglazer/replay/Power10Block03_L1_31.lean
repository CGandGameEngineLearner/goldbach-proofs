import Power10Common
import Power10Block03_L0_31
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part9184 : Covered 4815060998 4819255302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9192 : Covered 4819255302 4823449606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9200 : Covered 4823449606 4827643910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9208 : Covered 4827643910 4831838214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9216 : Covered 4831838214 4836032518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9224 : Covered 4836032518 4840226822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9232 : Covered 4840226822 4844421126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9240 : Covered 4844421126 4848615430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
