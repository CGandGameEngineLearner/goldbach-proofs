import Power10Common
import Power10Block00_L0_18
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part1152 : Covered 603979782 608174086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1160 : Covered 608174086 612368390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1168 : Covered 612368390 616562694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1176 : Covered 616562694 620756998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1184 : Covered 620756998 624951302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1192 : Covered 624951302 629145606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1200 : Covered 629145606 633339910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1208 : Covered 633339910 637534214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
