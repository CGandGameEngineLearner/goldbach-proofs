import Power10Common
import Power10Block02_L0_3
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part4992 : Covered 2617245702 2621440006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5000 : Covered 2621440006 2625634310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5008 : Covered 2625634310 2629828614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5016 : Covered 2629828614 2634022918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5024 : Covered 2634022918 2638217222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5032 : Covered 2638217222 2642411526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5040 : Covered 2642411526 2646605830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5048 : Covered 2646605830 2650800134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
