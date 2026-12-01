import GoldbachBand04Common
import GoldbachBand04Shard15_L0_10
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_80 : Covered 39997662210 40001856514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_81 : Covered 40001856514 40006050818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_82 : Covered 40006050818 40010245122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_83 : Covered 40010245122 40014439426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_84 : Covered 40014439426 40018633730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_85 : Covered 40018633730 40022828034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_86 : Covered 40022828034 40027022338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_87 : Covered 40027022338 40031216642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
