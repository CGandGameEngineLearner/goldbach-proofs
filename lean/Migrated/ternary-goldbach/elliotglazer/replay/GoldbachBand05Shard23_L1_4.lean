import GoldbachBand05Common
import GoldbachBand05Shard23_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_32 : Covered 58586817538 58591011842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_33 : Covered 58591011842 58595206146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_34 : Covered 58595206146 58599400450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_35 : Covered 58599400450 58603594754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_36 : Covered 58603594754 58607789058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_37 : Covered 58607789058 58611983362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_38 : Covered 58611983362 58616177666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_39 : Covered 58616177666 58620371970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
