import GoldbachBand04Common
import GoldbachBand04Shard14_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_8 : Covered 39158801410 39162995714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_9 : Covered 39162995714 39167190018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_10 : Covered 39167190018 39171384322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_11 : Covered 39171384322 39175578626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_12 : Covered 39175578626 39179772930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_13 : Covered 39179772930 39183967234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_14 : Covered 39183967234 39188161538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_15 : Covered 39188161538 39192355842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
