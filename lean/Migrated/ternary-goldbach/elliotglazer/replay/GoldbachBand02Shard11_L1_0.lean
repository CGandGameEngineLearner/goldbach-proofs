import GoldbachBand02Common
import GoldbachBand02Shard11_L0_0
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_0 : Covered 21408506882 21412701186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_1 : Covered 21412701186 21416895490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_2 : Covered 21416895490 21421089794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_3 : Covered 21421089794 21425284098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_4 : Covered 21425284098 21429478402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_5 : Covered 21429478402 21433672706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_6 : Covered 21433672706 21437867010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_7 : Covered 21437867010 21442061314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
