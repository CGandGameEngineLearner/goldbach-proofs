import GoldbachBand04Common
import GoldbachBand04Shard25_L0_15
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_120 : Covered 45534143490 45538337794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_121 : Covered 45538337794 45542532098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_122 : Covered 45542532098 45546726402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_123 : Covered 45546726402 45550920706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_124 : Covered 45550920706 45555115010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_125 : Covered 45555115010 45559309314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_126 : Covered 45559309314 45563503618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_127 : Covered 45563503618 45567697922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
