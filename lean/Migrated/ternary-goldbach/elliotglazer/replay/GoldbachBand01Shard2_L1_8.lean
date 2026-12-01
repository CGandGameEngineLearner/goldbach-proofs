import GoldbachBand01Common
import GoldbachBand01Shard2_L0_8
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_64 : Covered 12550136834 12554331138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_65 : Covered 12554331138 12558525442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_66 : Covered 12558525442 12562719746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_67 : Covered 12562719746 12566914050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_68 : Covered 12566914050 12571108354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_69 : Covered 12571108354 12575302658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_70 : Covered 12575302658 12579496962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_71 : Covered 12579496962 12583691266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
