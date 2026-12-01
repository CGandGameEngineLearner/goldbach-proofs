import GoldbachBand04Common
import GoldbachBand04Shard23_L0_3
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_24 : Covered 44057748482 44061942786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_25 : Covered 44061942786 44066137090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_26 : Covered 44066137090 44070331394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_27 : Covered 44070331394 44074525698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_28 : Covered 44074525698 44078720002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_29 : Covered 44078720002 44082914306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_30 : Covered 44082914306 44087108610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_31 : Covered 44087108610 44091302914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
