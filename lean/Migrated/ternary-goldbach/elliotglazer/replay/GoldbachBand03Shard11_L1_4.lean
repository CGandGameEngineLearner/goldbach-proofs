import GoldbachBand03Common
import GoldbachBand03Shard11_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_32 : Covered 27985175554 27989369858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_33 : Covered 27989369858 27993564162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_34 : Covered 27993564162 27997758466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_35 : Covered 27997758466 28001952770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_36 : Covered 28001952770 28006147074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_37 : Covered 28006147074 28010341378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_38 : Covered 28010341378 28014535682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_39 : Covered 28014535682 28018729986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
