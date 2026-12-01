import GoldbachBand05Common
import GoldbachBand05Shard10_L0_3
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_24 : Covered 51573941250 51578135554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_25 : Covered 51578135554 51582329858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_26 : Covered 51582329858 51586524162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_27 : Covered 51586524162 51590718466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_28 : Covered 51590718466 51594912770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_29 : Covered 51594912770 51599107074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_30 : Covered 51599107074 51603301378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_31 : Covered 51603301378 51607495682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
