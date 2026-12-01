import GoldbachBand02Common
import GoldbachBand02Shard5_L0_5
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_40 : Covered 18355053570 18359247874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_41 : Covered 18359247874 18363442178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_42 : Covered 18363442178 18367636482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_43 : Covered 18367636482 18371830786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_44 : Covered 18371830786 18376025090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_45 : Covered 18376025090 18380219394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_46 : Covered 18380219394 18384413698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_47 : Covered 18384413698 18388608002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
