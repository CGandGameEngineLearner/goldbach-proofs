import GoldbachBand02Common
import GoldbachBand02Shard7_L0_8
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_64 : Covered 19529458690 19533652994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_65 : Covered 19533652994 19537847298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_66 : Covered 19537847298 19542041602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_67 : Covered 19542041602 19546235906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_68 : Covered 19546235906 19550430210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_69 : Covered 19550430210 19554624514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_70 : Covered 19554624514 19558818818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_71 : Covered 19558818818 19563013122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
