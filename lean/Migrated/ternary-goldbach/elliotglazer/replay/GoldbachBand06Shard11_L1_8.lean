import GoldbachBand06Common
import GoldbachBand06Shard11_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_64 : Covered 73753420802 73757615106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_65 : Covered 73757615106 73761809410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_66 : Covered 73761809410 73766003714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_67 : Covered 73766003714 73770198018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_68 : Covered 73770198018 73774392322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_69 : Covered 73774392322 73778586626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_70 : Covered 73778586626 73782780930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_71 : Covered 73782780930 73786975234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
