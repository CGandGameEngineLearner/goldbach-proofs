import Power10Common
import Power10Block07_L0_19
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part18016 : Covered 9445572614 9449766918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18024 : Covered 9449766918 9453961222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18032 : Covered 9453961222 9458155526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18040 : Covered 9458155526 9462349830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18048 : Covered 9462349830 9466544134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18056 : Covered 9466544134 9470738438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18064 : Covered 9470738438 9474932742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18072 : Covered 9474932742 9479127046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
