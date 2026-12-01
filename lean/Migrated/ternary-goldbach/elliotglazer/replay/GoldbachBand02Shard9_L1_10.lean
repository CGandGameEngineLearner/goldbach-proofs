import GoldbachBand02Common
import GoldbachBand02Shard9_L0_10
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_80 : Covered 20670309378 20674503682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_81 : Covered 20674503682 20678697986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_82 : Covered 20678697986 20682892290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_83 : Covered 20682892290 20687086594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_84 : Covered 20687086594 20691280898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_85 : Covered 20691280898 20695475202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_86 : Covered 20695475202 20699669506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_87 : Covered 20699669506 20703863810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
