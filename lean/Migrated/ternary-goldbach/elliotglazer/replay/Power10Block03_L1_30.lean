import Power10Common
import Power10Block03_L0_30
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part9120 : Covered 4781506566 4785700870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9128 : Covered 4785700870 4789895174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9136 : Covered 4789895174 4794089478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9144 : Covered 4794089478 4798283782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9152 : Covered 4798283782 4802478086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9160 : Covered 4802478086 4806672390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9168 : Covered 4806672390 4810866694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9176 : Covered 4810866694 4815060998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
