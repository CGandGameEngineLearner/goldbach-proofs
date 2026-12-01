import GoldbachBand04Common
import GoldbachBand04Shard2_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_8 : Covered 32716350466 32720544770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_9 : Covered 32720544770 32724739074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_10 : Covered 32724739074 32728933378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_11 : Covered 32728933378 32733127682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_12 : Covered 32733127682 32737321986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_13 : Covered 32737321986 32741516290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_14 : Covered 32741516290 32745710594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_15 : Covered 32745710594 32749904898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
