import Power10Common
import Power10Block03_L0_11
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part7904 : Covered 4143972358 4148166662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7912 : Covered 4148166662 4152360966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7920 : Covered 4152360966 4156555270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7928 : Covered 4156555270 4160749574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7936 : Covered 4160749574 4164943878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7944 : Covered 4164943878 4169138182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7952 : Covered 4169138182 4173332486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7960 : Covered 4173332486 4177526790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
