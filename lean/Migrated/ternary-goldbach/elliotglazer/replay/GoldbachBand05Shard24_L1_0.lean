import GoldbachBand05Common
import GoldbachBand05Shard24_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_0 : Covered 58989470722 58993665026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_1 : Covered 58993665026 58997859330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_2 : Covered 58997859330 59002053634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_3 : Covered 59002053634 59006247938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_4 : Covered 59006247938 59010442242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_5 : Covered 59010442242 59014636546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_6 : Covered 59014636546 59018830850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_7 : Covered 59018830850 59023025154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
