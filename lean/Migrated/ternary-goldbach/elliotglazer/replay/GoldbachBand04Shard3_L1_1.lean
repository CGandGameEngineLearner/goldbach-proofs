import GoldbachBand04Common
import GoldbachBand04Shard3_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_8 : Covered 33253221378 33257415682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_9 : Covered 33257415682 33261609986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_10 : Covered 33261609986 33265804290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_11 : Covered 33265804290 33269998594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_12 : Covered 33269998594 33274192898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_13 : Covered 33274192898 33278387202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_14 : Covered 33278387202 33282581506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_15 : Covered 33282581506 33286775810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
