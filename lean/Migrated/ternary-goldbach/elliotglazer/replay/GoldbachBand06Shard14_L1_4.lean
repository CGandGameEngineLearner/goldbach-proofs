import GoldbachBand06Common
import GoldbachBand06Shard14_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_32 : Covered 75229815810 75234010114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_33 : Covered 75234010114 75238204418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_34 : Covered 75238204418 75242398722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_35 : Covered 75242398722 75246593026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_36 : Covered 75246593026 75250787330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_37 : Covered 75250787330 75254981634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_38 : Covered 75254981634 75259175938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_39 : Covered 75259175938 75263370242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
