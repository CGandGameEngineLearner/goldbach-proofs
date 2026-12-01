import GoldbachBand05Common
import GoldbachBand05Shard12_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_8 : Covered 52580574210 52584768514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_9 : Covered 52584768514 52588962818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_10 : Covered 52588962818 52593157122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_11 : Covered 52593157122 52597351426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_12 : Covered 52597351426 52601545730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_13 : Covered 52601545730 52605740034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_14 : Covered 52605740034 52609934338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_15 : Covered 52609934338 52614128642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
