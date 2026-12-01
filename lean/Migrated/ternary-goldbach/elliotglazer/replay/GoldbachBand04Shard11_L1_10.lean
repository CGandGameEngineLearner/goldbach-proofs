import GoldbachBand04Common
import GoldbachBand04Shard11_L0_10
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_80 : Covered 37850178562 37854372866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_81 : Covered 37854372866 37858567170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_82 : Covered 37858567170 37862761474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_83 : Covered 37862761474 37866955778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_84 : Covered 37866955778 37871150082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_85 : Covered 37871150082 37875344386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_86 : Covered 37875344386 37879538690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_87 : Covered 37879538690 37883732994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
