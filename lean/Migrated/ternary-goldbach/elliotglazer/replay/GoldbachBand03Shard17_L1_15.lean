import GoldbachBand03Common
import GoldbachBand03Shard17_L0_15
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_120 : Covered 31575499778 31579694082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_121 : Covered 31579694082 31583888386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_122 : Covered 31583888386 31588082690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_123 : Covered 31588082690 31592276994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_124 : Covered 31592276994 31596471298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_125 : Covered 31596471298 31600665602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_126 : Covered 31600665602 31604859906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_127 : Covered 31604859906 31609054210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
