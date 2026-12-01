import GoldbachBand06Common
import GoldbachBand06Shard9_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_80 : Covered 72746787842 72750982146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_81 : Covered 72750982146 72755176450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_82 : Covered 72755176450 72759370754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_83 : Covered 72759370754 72763565058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_84 : Covered 72763565058 72767759362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_85 : Covered 72767759362 72771953666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_86 : Covered 72771953666 72776147970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_87 : Covered 72776147970 72780342274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
