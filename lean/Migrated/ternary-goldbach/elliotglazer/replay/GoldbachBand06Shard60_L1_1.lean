import GoldbachBand06Common
import GoldbachBand06Shard60_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr60_8 : Covered 99825214466 99829408770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_9 : Covered 99829408770 99833603074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_10 : Covered 99833603074 99837797378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_11 : Covered 99837797378 99841991682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_12 : Covered 99841991682 99846185986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_13 : Covered 99846185986 99850380290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_14 : Covered 99850380290 99854574594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_15 : Covered 99854574594 99858768898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
