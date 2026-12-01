import GoldbachBand06Common
import GoldbachBand06Shard15_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_64 : Covered 75900904450 75905098754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_65 : Covered 75905098754 75909293058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_66 : Covered 75909293058 75913487362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_67 : Covered 75913487362 75917681666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_68 : Covered 75917681666 75921875970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_69 : Covered 75921875970 75926070274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_70 : Covered 75926070274 75930264578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_71 : Covered 75930264578 75934458882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
