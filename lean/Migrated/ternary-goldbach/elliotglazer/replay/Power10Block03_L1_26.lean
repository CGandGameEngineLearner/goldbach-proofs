import Power10Common
import Power10Block03_L0_26
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part8864 : Covered 4647288838 4651483142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8872 : Covered 4651483142 4655677446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8880 : Covered 4655677446 4659871750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8888 : Covered 4659871750 4664066054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8896 : Covered 4664066054 4668260358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8904 : Covered 4668260358 4672454662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8912 : Covered 4672454662 4676648966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8920 : Covered 4676648966 4680843270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
