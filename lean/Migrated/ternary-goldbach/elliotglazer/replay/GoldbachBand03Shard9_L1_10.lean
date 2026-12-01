import GoldbachBand03Common
import GoldbachBand03Shard9_L0_10
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_80 : Covered 27112760322 27116954626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_81 : Covered 27116954626 27121148930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_82 : Covered 27121148930 27125343234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_83 : Covered 27125343234 27129537538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_84 : Covered 27129537538 27133731842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_85 : Covered 27133731842 27137926146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_86 : Covered 27137926146 27142120450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_87 : Covered 27142120450 27146314754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
