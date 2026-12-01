import GoldbachBand06Common
import GoldbachBand06Shard24_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_0 : Covered 80464307202 80468501506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_1 : Covered 80468501506 80472695810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_2 : Covered 80472695810 80476890114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_3 : Covered 80476890114 80481084418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_4 : Covered 80481084418 80485278722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_5 : Covered 80485278722 80489473026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_6 : Covered 80489473026 80493667330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_7 : Covered 80493667330 80497861634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
