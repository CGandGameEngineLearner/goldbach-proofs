import GoldbachBand02Common
import GoldbachBand02Shard3_L0_15
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_120 : Covered 17616856066 17621050370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_121 : Covered 17621050370 17625244674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_122 : Covered 17625244674 17629438978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_123 : Covered 17629438978 17633633282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_124 : Covered 17633633282 17637827586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_125 : Covered 17637827586 17642021890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_126 : Covered 17642021890 17646216194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_127 : Covered 17646216194 17650410498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
