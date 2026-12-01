import GoldbachBand03Common
import GoldbachBand03Shard8_L0_0
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_0 : Covered 26240345090 26244539394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_1 : Covered 26244539394 26248733698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_2 : Covered 26248733698 26252928002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_3 : Covered 26252928002 26257122306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_4 : Covered 26257122306 26261316610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_5 : Covered 26261316610 26265510914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_6 : Covered 26265510914 26269705218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_7 : Covered 26269705218 26273899522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
