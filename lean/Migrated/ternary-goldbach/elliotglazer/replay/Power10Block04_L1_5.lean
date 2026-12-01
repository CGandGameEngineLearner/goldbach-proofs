import Power10Common
import Power10Block04_L0_5
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part9920 : Covered 5200936966 5205131270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9928 : Covered 5205131270 5209325574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9936 : Covered 5209325574 5213519878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9944 : Covered 5213519878 5217714182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9952 : Covered 5217714182 5221908486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9960 : Covered 5221908486 5226102790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9968 : Covered 5226102790 5230297094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9976 : Covered 5230297094 5234491398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
