import GoldbachBand01Common
import GoldbachBand01Shard3_L0_4
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_32 : Covered 12952790018 12956984322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_33 : Covered 12956984322 12961178626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_34 : Covered 12961178626 12965372930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_35 : Covered 12965372930 12969567234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_36 : Covered 12969567234 12973761538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_37 : Covered 12973761538 12977955842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_38 : Covered 12977955842 12982150146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_39 : Covered 12982150146 12986344450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
