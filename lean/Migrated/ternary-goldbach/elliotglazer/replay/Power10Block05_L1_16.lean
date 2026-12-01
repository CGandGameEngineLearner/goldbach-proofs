import Power10Common
import Power10Block05_L0_16
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part13024 : Covered 6828326918 6832521222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13032 : Covered 6832521222 6836715526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13040 : Covered 6836715526 6840909830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13048 : Covered 6840909830 6845104134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13056 : Covered 6845104134 6849298438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13064 : Covered 6849298438 6853492742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13072 : Covered 6853492742 6857687046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13080 : Covered 6857687046 6861881350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
