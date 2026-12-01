import GoldbachBand04Common
import GoldbachBand04Shard1_L0_10
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_80 : Covered 32481469442 32485663746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_81 : Covered 32485663746 32489858050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_82 : Covered 32489858050 32494052354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_83 : Covered 32494052354 32498246658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_84 : Covered 32498246658 32502440962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_85 : Covered 32502440962 32506635266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_86 : Covered 32506635266 32510829570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_87 : Covered 32510829570 32515023874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
