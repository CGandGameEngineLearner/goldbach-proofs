import GoldbachBand03Common
import GoldbachBand03Shard11_L0_10
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_80 : Covered 28186502146 28190696450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_81 : Covered 28190696450 28194890754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_82 : Covered 28194890754 28199085058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_83 : Covered 28199085058 28203279362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_84 : Covered 28203279362 28207473666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_85 : Covered 28207473666 28211667970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_86 : Covered 28211667970 28215862274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_87 : Covered 28215862274 28220056578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
