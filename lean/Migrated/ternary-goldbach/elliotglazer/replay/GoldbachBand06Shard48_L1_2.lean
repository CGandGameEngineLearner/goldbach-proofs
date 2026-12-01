import GoldbachBand06Common
import GoldbachBand06Shard48_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr48_16 : Covered 93416317954 93420512258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_17 : Covered 93420512258 93424706562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_18 : Covered 93424706562 93428900866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_19 : Covered 93428900866 93433095170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_20 : Covered 93433095170 93437289474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_21 : Covered 93437289474 93441483778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_22 : Covered 93441483778 93445678082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_23 : Covered 93445678082 93449872386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
