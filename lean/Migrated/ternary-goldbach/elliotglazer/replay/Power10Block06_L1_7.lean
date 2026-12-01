import Power10Common
import Power10Block06_L0_7
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part14848 : Covered 7784628230 7788822534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14856 : Covered 7788822534 7793016838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14864 : Covered 7793016838 7797211142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14872 : Covered 7797211142 7801405446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14880 : Covered 7801405446 7805599750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14888 : Covered 7805599750 7809794054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14896 : Covered 7809794054 7813988358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14904 : Covered 7813988358 7818182662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
