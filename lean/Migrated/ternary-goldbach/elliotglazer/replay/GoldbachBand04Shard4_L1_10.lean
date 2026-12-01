import GoldbachBand04Common
import GoldbachBand04Shard4_L0_10
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_80 : Covered 34092082178 34096276482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_81 : Covered 34096276482 34100470786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_82 : Covered 34100470786 34104665090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_83 : Covered 34104665090 34108859394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_84 : Covered 34108859394 34113053698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_85 : Covered 34113053698 34117248002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_86 : Covered 34117248002 34121442306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_87 : Covered 34121442306 34125636610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
