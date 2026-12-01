import GoldbachBand05Common
import GoldbachBand05Shard3_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_0 : Covered 47715181570 47719375874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_1 : Covered 47719375874 47723570178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_2 : Covered 47723570178 47727764482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_3 : Covered 47727764482 47731958786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_4 : Covered 47731958786 47736153090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_5 : Covered 47736153090 47740347394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_6 : Covered 47740347394 47744541698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_7 : Covered 47744541698 47748736002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
