import GoldbachBand05Common
import GoldbachBand05Shard11_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_16 : Covered 52077257730 52081452034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_17 : Covered 52081452034 52085646338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_18 : Covered 52085646338 52089840642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_19 : Covered 52089840642 52094034946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_20 : Covered 52094034946 52098229250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_21 : Covered 52098229250 52102423554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_22 : Covered 52102423554 52106617858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_23 : Covered 52106617858 52110812162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
