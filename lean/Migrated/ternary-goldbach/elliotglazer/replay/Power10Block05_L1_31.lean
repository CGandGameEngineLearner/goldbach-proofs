import Power10Common
import Power10Block05_L0_31
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part13984 : Covered 7331643398 7335837702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13992 : Covered 7335837702 7340032006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14000 : Covered 7340032006 7344226310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14008 : Covered 7344226310 7348420614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14016 : Covered 7348420614 7352614918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14024 : Covered 7352614918 7356809222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14032 : Covered 7356809222 7361003526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14040 : Covered 7361003526 7365197830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
