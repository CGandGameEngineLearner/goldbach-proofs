import GoldbachBand02Common
import GoldbachBand02Shard1_L0_3
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_24 : Covered 16140461058 16144655362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_25 : Covered 16144655362 16148849666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_26 : Covered 16148849666 16153043970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_27 : Covered 16153043970 16157238274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_28 : Covered 16157238274 16161432578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_29 : Covered 16161432578 16165626882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_30 : Covered 16165626882 16169821186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_31 : Covered 16169821186 16174015490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
