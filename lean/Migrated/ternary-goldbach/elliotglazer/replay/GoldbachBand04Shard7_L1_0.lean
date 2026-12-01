import GoldbachBand04Common
import GoldbachBand04Shard7_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_0 : Covered 35367150594 35371344898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_1 : Covered 35371344898 35375539202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_2 : Covered 35375539202 35379733506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_3 : Covered 35379733506 35383927810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_4 : Covered 35383927810 35388122114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_5 : Covered 35388122114 35392316418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_6 : Covered 35392316418 35396510722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_7 : Covered 35396510722 35400705026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
