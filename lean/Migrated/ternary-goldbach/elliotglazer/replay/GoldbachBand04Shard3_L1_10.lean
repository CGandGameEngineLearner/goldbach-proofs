import GoldbachBand04Common
import GoldbachBand04Shard3_L0_10
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_80 : Covered 33555211266 33559405570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_81 : Covered 33559405570 33563599874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_82 : Covered 33563599874 33567794178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_83 : Covered 33567794178 33571988482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_84 : Covered 33571988482 33576182786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_85 : Covered 33576182786 33580377090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_86 : Covered 33580377090 33584571394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_87 : Covered 33584571394 33588765698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
