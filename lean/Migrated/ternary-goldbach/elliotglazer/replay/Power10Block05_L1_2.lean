import Power10Common
import Power10Block05_L0_2
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part12128 : Covered 6358564870 6362759174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12136 : Covered 6362759174 6366953478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12144 : Covered 6366953478 6371147782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12152 : Covered 6371147782 6375342086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12160 : Covered 6375342086 6379536390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12168 : Covered 6379536390 6383730694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12176 : Covered 6383730694 6387924998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12184 : Covered 6387924998 6392119302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
