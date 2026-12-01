import Power10Common
import Power10Block07_L0_18
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part17952 : Covered 9412018182 9416212486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17960 : Covered 9416212486 9420406790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17968 : Covered 9420406790 9424601094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17976 : Covered 9424601094 9428795398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17984 : Covered 9428795398 9432989702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17992 : Covered 9432989702 9437184006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18000 : Covered 9437184006 9441378310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18008 : Covered 9441378310 9445572614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
