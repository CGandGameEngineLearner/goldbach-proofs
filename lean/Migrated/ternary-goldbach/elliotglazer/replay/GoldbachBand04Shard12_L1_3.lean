import GoldbachBand04Common
import GoldbachBand04Shard12_L0_3
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_24 : Covered 38152168450 38156362754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_25 : Covered 38156362754 38160557058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_26 : Covered 38160557058 38164751362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_27 : Covered 38164751362 38168945666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_28 : Covered 38168945666 38173139970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_29 : Covered 38173139970 38177334274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_30 : Covered 38177334274 38181528578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_31 : Covered 38181528578 38185722882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
