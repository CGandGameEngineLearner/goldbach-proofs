import GoldbachBand04Common
import GoldbachBand04Shard10_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_8 : Covered 37011317762 37015512066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_9 : Covered 37015512066 37019706370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_10 : Covered 37019706370 37023900674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_11 : Covered 37023900674 37028094978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_12 : Covered 37028094978 37032289282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_13 : Covered 37032289282 37036483586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_14 : Covered 37036483586 37040677890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_15 : Covered 37040677890 37044872194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
