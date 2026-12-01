import GoldbachBand04Common
import GoldbachBand04Shard23_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_0 : Covered 43957085186 43961279490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_1 : Covered 43961279490 43965473794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_2 : Covered 43965473794 43969668098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_3 : Covered 43969668098 43973862402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_4 : Covered 43973862402 43978056706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_5 : Covered 43978056706 43982251010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_6 : Covered 43982251010 43986445314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_7 : Covered 43986445314 43990639618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
