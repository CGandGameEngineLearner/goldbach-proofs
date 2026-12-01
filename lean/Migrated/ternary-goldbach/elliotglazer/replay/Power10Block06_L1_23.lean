import Power10Common
import Power10Block06_L0_23
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part15872 : Covered 8321499142 8325693446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15880 : Covered 8325693446 8329887750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15888 : Covered 8329887750 8334082054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15896 : Covered 8334082054 8338276358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15904 : Covered 8338276358 8342470662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15912 : Covered 8342470662 8346664966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15920 : Covered 8346664966 8350859270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15928 : Covered 8350859270 8355053574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
