import Power10Common
import Power10Block06_L0_25
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part16000 : Covered 8388608006 8392802310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16008 : Covered 8392802310 8396996614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16016 : Covered 8396996614 8401190918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16024 : Covered 8401190918 8405385222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16032 : Covered 8405385222 8409579526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16040 : Covered 8409579526 8413773830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16048 : Covered 8413773830 8417968134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16056 : Covered 8417968134 8422162438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
