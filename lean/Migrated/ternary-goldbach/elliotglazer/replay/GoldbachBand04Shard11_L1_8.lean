import GoldbachBand04Common
import GoldbachBand04Shard11_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_64 : Covered 37783069698 37787264002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_65 : Covered 37787264002 37791458306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_66 : Covered 37791458306 37795652610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_67 : Covered 37795652610 37799846914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_68 : Covered 37799846914 37804041218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_69 : Covered 37804041218 37808235522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_70 : Covered 37808235522 37812429826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_71 : Covered 37812429826 37816624130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
