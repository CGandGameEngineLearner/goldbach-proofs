import GoldbachBand02Common
import GoldbachBand02Shard1_L0_12
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_96 : Covered 16442450946 16446645250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_97 : Covered 16446645250 16450839554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_97 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_98 : Covered 16450839554 16455033858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_98 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_99 : Covered 16455033858 16459228162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_99 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_100 : Covered 16459228162 16463422466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_100 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_101 : Covered 16463422466 16467616770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_101 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_102 : Covered 16467616770 16471811074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_102 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_103 : Covered 16471811074 16476005378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_103 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
