import GoldbachBand02Common
import GoldbachBand02Shard3_L0_10
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_80 : Covered 17449083906 17453278210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_81 : Covered 17453278210 17457472514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_82 : Covered 17457472514 17461666818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_83 : Covered 17461666818 17465861122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_84 : Covered 17465861122 17470055426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_85 : Covered 17470055426 17474249730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_86 : Covered 17474249730 17478444034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_87 : Covered 17478444034 17482638338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
