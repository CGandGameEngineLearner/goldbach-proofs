import GoldbachBand04Common
import GoldbachBand04Shard26_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr26_8 : Covered 45601252354 45605446658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_9 : Covered 45605446658 45609640962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_10 : Covered 45609640962 45613835266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_11 : Covered 45613835266 45618029570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_12 : Covered 45618029570 45622223874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_13 : Covered 45622223874 45626418178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_14 : Covered 45626418178 45630612482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_15 : Covered 45630612482 45634806786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
