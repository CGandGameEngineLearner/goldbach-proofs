import Power10Common
import Power10Block02_L0_35
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part7040 : Covered 3690987526 3695181830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7048 : Covered 3695181830 3699376134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7056 : Covered 3699376134 3703570438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7064 : Covered 3703570438 3707764742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7072 : Covered 3707764742 3711959046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7080 : Covered 3711959046 3716153350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7088 : Covered 3716153350 3720347654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7096 : Covered 3720347654 3724541958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
