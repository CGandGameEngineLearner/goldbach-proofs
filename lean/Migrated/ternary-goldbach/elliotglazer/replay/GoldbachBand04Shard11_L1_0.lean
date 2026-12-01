import GoldbachBand04Common
import GoldbachBand04Shard11_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_0 : Covered 37514634242 37518828546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_1 : Covered 37518828546 37523022850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_2 : Covered 37523022850 37527217154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_3 : Covered 37527217154 37531411458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_4 : Covered 37531411458 37535605762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_5 : Covered 37535605762 37539800066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_6 : Covered 37539800066 37543994370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_7 : Covered 37543994370 37548188674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
