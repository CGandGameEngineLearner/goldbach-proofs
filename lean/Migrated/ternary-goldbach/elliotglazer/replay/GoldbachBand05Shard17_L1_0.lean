import GoldbachBand05Common
import GoldbachBand05Shard17_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_0 : Covered 55231374338 55235568642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_1 : Covered 55235568642 55239762946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_2 : Covered 55239762946 55243957250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_3 : Covered 55243957250 55248151554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_4 : Covered 55248151554 55252345858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_5 : Covered 55252345858 55256540162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_6 : Covered 55256540162 55260734466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_7 : Covered 55260734466 55264928770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
