import GoldbachBand04Common
import GoldbachBand04Shard1_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_8 : Covered 32179479554 32183673858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_9 : Covered 32183673858 32187868162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_10 : Covered 32187868162 32192062466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_11 : Covered 32192062466 32196256770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_12 : Covered 32196256770 32200451074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_13 : Covered 32200451074 32204645378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_14 : Covered 32204645378 32208839682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_15 : Covered 32208839682 32213033986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
