import GoldbachBand05Common
import GoldbachBand05Shard10_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_64 : Covered 51741713410 51745907714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_65 : Covered 51745907714 51750102018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_66 : Covered 51750102018 51754296322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_67 : Covered 51754296322 51758490626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_68 : Covered 51758490626 51762684930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_69 : Covered 51762684930 51766879234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_70 : Covered 51766879234 51771073538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_71 : Covered 51771073538 51775267842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
