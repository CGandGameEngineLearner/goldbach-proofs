import GoldbachBand05Common
import GoldbachBand05Shard11_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_40 : Covered 52177921026 52182115330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_41 : Covered 52182115330 52186309634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_42 : Covered 52186309634 52190503938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_43 : Covered 52190503938 52194698242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_44 : Covered 52194698242 52198892546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_45 : Covered 52198892546 52203086850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_46 : Covered 52203086850 52207281154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_47 : Covered 52207281154 52211475458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
