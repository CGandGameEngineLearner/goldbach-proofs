import GoldbachBand02Common
import GoldbachBand02Shard4_L0_0
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_0 : Covered 17650410498 17654604802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_1 : Covered 17654604802 17658799106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_2 : Covered 17658799106 17662993410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_3 : Covered 17662993410 17667187714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_4 : Covered 17667187714 17671382018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_5 : Covered 17671382018 17675576322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_6 : Covered 17675576322 17679770626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_7 : Covered 17679770626 17683964930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
