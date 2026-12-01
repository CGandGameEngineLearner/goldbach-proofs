import Power10Common
import Power10Block04_L0_35
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part11840 : Covered 6207569926 6211764230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11848 : Covered 6211764230 6215958534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11856 : Covered 6215958534 6220152838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11864 : Covered 6220152838 6224347142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11872 : Covered 6224347142 6228541446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11880 : Covered 6228541446 6232735750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11888 : Covered 6232735750 6236930054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11896 : Covered 6236930054 6241124358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
