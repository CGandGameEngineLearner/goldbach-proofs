import GoldbachBand03Common
import GoldbachBand03Shard8_L0_10
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_80 : Covered 26575889410 26580083714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_81 : Covered 26580083714 26584278018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_82 : Covered 26584278018 26588472322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_83 : Covered 26588472322 26592666626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_84 : Covered 26592666626 26596860930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_85 : Covered 26596860930 26601055234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_86 : Covered 26601055234 26605249538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_87 : Covered 26605249538 26609443842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
