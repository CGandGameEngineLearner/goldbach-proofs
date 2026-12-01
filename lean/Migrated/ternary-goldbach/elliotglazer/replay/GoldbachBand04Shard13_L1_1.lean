import GoldbachBand04Common
import GoldbachBand04Shard13_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_8 : Covered 38621930498 38626124802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_9 : Covered 38626124802 38630319106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_10 : Covered 38630319106 38634513410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_11 : Covered 38634513410 38638707714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_12 : Covered 38638707714 38642902018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_13 : Covered 38642902018 38647096322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_14 : Covered 38647096322 38651290626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_15 : Covered 38651290626 38655484930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
