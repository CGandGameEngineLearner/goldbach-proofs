import Power10Common
import Power10Block03_L0_9
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part7776 : Covered 4076863494 4081057798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7784 : Covered 4081057798 4085252102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7792 : Covered 4085252102 4089446406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7800 : Covered 4089446406 4093640710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7808 : Covered 4093640710 4097835014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7816 : Covered 4097835014 4102029318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7824 : Covered 4102029318 4106223622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7832 : Covered 4106223622 4110417926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
