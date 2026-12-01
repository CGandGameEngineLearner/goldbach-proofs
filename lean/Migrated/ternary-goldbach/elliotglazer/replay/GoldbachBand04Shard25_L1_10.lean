import GoldbachBand04Common
import GoldbachBand04Shard25_L0_10
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_80 : Covered 45366371330 45370565634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_81 : Covered 45370565634 45374759938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_82 : Covered 45374759938 45378954242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_83 : Covered 45378954242 45383148546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_84 : Covered 45383148546 45387342850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_85 : Covered 45387342850 45391537154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_86 : Covered 45391537154 45395731458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_87 : Covered 45395731458 45399925762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
