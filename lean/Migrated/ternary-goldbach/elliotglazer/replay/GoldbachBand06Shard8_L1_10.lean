import GoldbachBand06Common
import GoldbachBand06Shard8_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_80 : Covered 72209916930 72214111234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_81 : Covered 72214111234 72218305538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_82 : Covered 72218305538 72222499842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_83 : Covered 72222499842 72226694146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_84 : Covered 72226694146 72230888450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_85 : Covered 72230888450 72235082754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_86 : Covered 72235082754 72239277058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_87 : Covered 72239277058 72243471362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
