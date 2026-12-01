import GoldbachBand01Common
import GoldbachBand01Shard2_L0_1
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_8 : Covered 12315255810 12319450114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_9 : Covered 12319450114 12323644418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_10 : Covered 12323644418 12327838722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_11 : Covered 12327838722 12332033026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_12 : Covered 12332033026 12336227330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_13 : Covered 12336227330 12340421634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_14 : Covered 12340421634 12344615938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_15 : Covered 12344615938 12348810242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
