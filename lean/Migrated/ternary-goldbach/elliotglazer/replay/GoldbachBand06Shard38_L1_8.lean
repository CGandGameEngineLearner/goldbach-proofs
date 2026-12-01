import GoldbachBand06Common
import GoldbachBand06Shard38_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr38_64 : Covered 88248935426 88253129730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_65 : Covered 88253129730 88257324034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_66 : Covered 88257324034 88261518338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_67 : Covered 88261518338 88265712642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_68 : Covered 88265712642 88269906946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_69 : Covered 88269906946 88274101250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_70 : Covered 88274101250 88278295554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_71 : Covered 88278295554 88282489858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
