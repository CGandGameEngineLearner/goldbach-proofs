import GoldbachBand05Common
import GoldbachBand05Shard23_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_8 : Covered 58486154242 58490348546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_9 : Covered 58490348546 58494542850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_10 : Covered 58494542850 58498737154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_11 : Covered 58498737154 58502931458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_12 : Covered 58502931458 58507125762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_13 : Covered 58507125762 58511320066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_14 : Covered 58511320066 58515514370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_15 : Covered 58515514370 58519708674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
