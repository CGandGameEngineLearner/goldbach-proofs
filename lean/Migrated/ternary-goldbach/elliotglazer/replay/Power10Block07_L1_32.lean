import Power10Common
import Power10Block07_L0_32
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part18848 : Covered 9881780230 9885974534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18856 : Covered 9885974534 9890168838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18864 : Covered 9890168838 9894363142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18872 : Covered 9894363142 9898557446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18880 : Covered 9898557446 9902751750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18888 : Covered 9902751750 9906946054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18896 : Covered 9906946054 9911140358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18904 : Covered 9911140358 9915334662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
