import GoldbachBand02Common
import GoldbachBand02Shard2_L0_2
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_16 : Covered 16643777538 16647971842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_17 : Covered 16647971842 16652166146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_18 : Covered 16652166146 16656360450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_19 : Covered 16656360450 16660554754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_20 : Covered 16660554754 16664749058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_21 : Covered 16664749058 16668943362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_22 : Covered 16668943362 16673137666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_23 : Covered 16673137666 16677331970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
