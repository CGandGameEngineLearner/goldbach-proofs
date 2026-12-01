import GoldbachBand04Common
import GoldbachBand04Shard1_L0_3
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_24 : Covered 32246588418 32250782722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_25 : Covered 32250782722 32254977026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_26 : Covered 32254977026 32259171330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_27 : Covered 32259171330 32263365634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_28 : Covered 32263365634 32267559938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_29 : Covered 32267559938 32271754242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_30 : Covered 32271754242 32275948546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_31 : Covered 32275948546 32280142850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
