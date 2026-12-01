import GoldbachBand03Common
import GoldbachBand03Shard11_L0_5
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_40 : Covered 28018729986 28022924290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_41 : Covered 28022924290 28027118594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_42 : Covered 28027118594 28031312898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_43 : Covered 28031312898 28035507202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_44 : Covered 28035507202 28039701506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_45 : Covered 28039701506 28043895810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_46 : Covered 28043895810 28048090114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_47 : Covered 28048090114 28052284418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
