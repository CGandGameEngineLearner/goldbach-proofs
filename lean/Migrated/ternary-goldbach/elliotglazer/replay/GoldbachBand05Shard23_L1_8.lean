import GoldbachBand05Common
import GoldbachBand05Shard23_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_64 : Covered 58721035266 58725229570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_65 : Covered 58725229570 58729423874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_66 : Covered 58729423874 58733618178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_67 : Covered 58733618178 58737812482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_68 : Covered 58737812482 58742006786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_69 : Covered 58742006786 58746201090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_70 : Covered 58746201090 58750395394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_71 : Covered 58750395394 58754589698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
