import GoldbachBand04Common
import GoldbachBand04Shard23_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_64 : Covered 44225520642 44229714946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_65 : Covered 44229714946 44233909250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_66 : Covered 44233909250 44238103554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_67 : Covered 44238103554 44242297858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_68 : Covered 44242297858 44246492162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_69 : Covered 44246492162 44250686466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_70 : Covered 44250686466 44254880770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_71 : Covered 44254880770 44259075074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
