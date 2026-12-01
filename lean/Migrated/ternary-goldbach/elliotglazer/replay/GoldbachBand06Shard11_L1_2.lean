import GoldbachBand06Common
import GoldbachBand06Shard11_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_16 : Covered 73552094210 73556288514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_17 : Covered 73556288514 73560482818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_18 : Covered 73560482818 73564677122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_19 : Covered 73564677122 73568871426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_20 : Covered 73568871426 73573065730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_21 : Covered 73573065730 73577260034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_22 : Covered 73577260034 73581454338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_23 : Covered 73581454338 73585648642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
