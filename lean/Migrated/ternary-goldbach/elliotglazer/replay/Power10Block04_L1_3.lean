import Power10Common
import Power10Block04_L0_3
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part9792 : Covered 5133828102 5138022406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9800 : Covered 5138022406 5142216710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9808 : Covered 5142216710 5146411014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9816 : Covered 5146411014 5150605318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9824 : Covered 5150605318 5154799622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9832 : Covered 5154799622 5158993926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9840 : Covered 5158993926 5163188230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9848 : Covered 5163188230 5167382534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
