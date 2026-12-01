import GoldbachBand03Common
import GoldbachBand03Shard2_L0_1
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_8 : Covered 23052674050 23056868354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_9 : Covered 23056868354 23061062658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_10 : Covered 23061062658 23065256962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_11 : Covered 23065256962 23069451266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_12 : Covered 23069451266 23073645570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_13 : Covered 23073645570 23077839874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_14 : Covered 23077839874 23082034178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_15 : Covered 23082034178 23086228482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
