import GoldbachBand01Common
import GoldbachBand01Shard7_L0_8
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_64 : Covered 15234491394 15238685698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_65 : Covered 15238685698 15242880002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_66 : Covered 15242880002 15247074306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_67 : Covered 15247074306 15251268610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_68 : Covered 15251268610 15255462914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_69 : Covered 15255462914 15259657218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_70 : Covered 15259657218 15263851522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_71 : Covered 15263851522 15268045826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
