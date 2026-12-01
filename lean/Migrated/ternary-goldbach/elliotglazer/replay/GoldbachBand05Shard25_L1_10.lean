import GoldbachBand05Common
import GoldbachBand05Shard25_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_80 : Covered 59861885954 59866080258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_81 : Covered 59866080258 59870274562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_82 : Covered 59870274562 59874468866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_83 : Covered 59874468866 59878663170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_84 : Covered 59878663170 59882857474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_85 : Covered 59882857474 59887051778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_86 : Covered 59887051778 59891246082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_87 : Covered 59891246082 59895440386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
