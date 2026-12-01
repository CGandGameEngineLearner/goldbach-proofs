import Power10Common
import Power10Block02_L0_11
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part5504 : Covered 2885681158 2889875462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5512 : Covered 2889875462 2894069766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5520 : Covered 2894069766 2898264070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5528 : Covered 2898264070 2902458374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5536 : Covered 2902458374 2906652678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5544 : Covered 2906652678 2910846982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5552 : Covered 2910846982 2915041286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5560 : Covered 2915041286 2919235590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
