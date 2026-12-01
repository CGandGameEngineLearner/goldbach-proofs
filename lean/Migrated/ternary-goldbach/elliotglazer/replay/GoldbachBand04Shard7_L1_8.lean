import GoldbachBand04Common
import GoldbachBand04Shard7_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_64 : Covered 35635586050 35639780354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_65 : Covered 35639780354 35643974658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_66 : Covered 35643974658 35648168962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_67 : Covered 35648168962 35652363266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_68 : Covered 35652363266 35656557570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_69 : Covered 35656557570 35660751874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_70 : Covered 35660751874 35664946178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_71 : Covered 35664946178 35669140482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
