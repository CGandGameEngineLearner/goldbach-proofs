import Power10Common
import Power10Block07_L0_0
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part16800 : Covered 8808038406 8812232710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16808 : Covered 8812232710 8816427014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16816 : Covered 8816427014 8820621318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16824 : Covered 8820621318 8824815622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16832 : Covered 8824815622 8829009926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16840 : Covered 8829009926 8833204230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16848 : Covered 8833204230 8837398534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16856 : Covered 8837398534 8841592838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
