import GoldbachBand02Common
import GoldbachBand02Shard11_L0_2
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_16 : Covered 21475615746 21479810050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_17 : Covered 21479810050 21484004354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_18 : Covered 21484004354 21488198658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_19 : Covered 21488198658 21492392962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_20 : Covered 21492392962 21496587266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_21 : Covered 21496587266 21500781570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_22 : Covered 21500781570 21504975874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_23 : Covered 21504975874 21509170178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
