import GoldbachBand05Common
import GoldbachBand05Shard36_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr36_16 : Covered 65499030530 65503224834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_17 : Covered 65503224834 65507419138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_18 : Covered 65507419138 65511613442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_19 : Covered 65511613442 65515807746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_20 : Covered 65515807746 65520002050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_21 : Covered 65520002050 65524196354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_22 : Covered 65524196354 65528390658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_23 : Covered 65528390658 65532584962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
