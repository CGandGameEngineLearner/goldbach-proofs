import Power10Common
import Power10Block04_L0_4
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part9856 : Covered 5167382534 5171576838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9864 : Covered 5171576838 5175771142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9872 : Covered 5175771142 5179965446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9880 : Covered 5179965446 5184159750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9888 : Covered 5184159750 5188354054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9896 : Covered 5188354054 5192548358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9904 : Covered 5192548358 5196742662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9912 : Covered 5196742662 5200936966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
