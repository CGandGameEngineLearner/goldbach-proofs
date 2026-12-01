import GoldbachBand01Common
import GoldbachBand01Shard5_L0_8
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_64 : Covered 14160749570 14164943874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_65 : Covered 14164943874 14169138178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_66 : Covered 14169138178 14173332482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_67 : Covered 14173332482 14177526786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_68 : Covered 14177526786 14181721090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_69 : Covered 14181721090 14185915394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_70 : Covered 14185915394 14190109698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_71 : Covered 14190109698 14194304002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
