import GoldbachBand02Common
import GoldbachBand02Shard1_L0_10
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_80 : Covered 16375342082 16379536386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_81 : Covered 16379536386 16383730690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_82 : Covered 16383730690 16387924994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_83 : Covered 16387924994 16392119298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_84 : Covered 16392119298 16396313602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_85 : Covered 16396313602 16400507906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_86 : Covered 16400507906 16404702210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_87 : Covered 16404702210 16408896514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
