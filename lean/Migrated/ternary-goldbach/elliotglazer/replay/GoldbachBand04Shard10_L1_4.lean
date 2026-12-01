import GoldbachBand04Common
import GoldbachBand04Shard10_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_32 : Covered 37111981058 37116175362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_33 : Covered 37116175362 37120369666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_34 : Covered 37120369666 37124563970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_35 : Covered 37124563970 37128758274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_36 : Covered 37128758274 37132952578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_37 : Covered 37132952578 37137146882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_38 : Covered 37137146882 37141341186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_39 : Covered 37141341186 37145535490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
