import GoldbachBand04Common
import GoldbachBand04Shard23_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_8 : Covered 43990639618 43994833922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_9 : Covered 43994833922 43999028226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_10 : Covered 43999028226 44003222530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_11 : Covered 44003222530 44007416834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_12 : Covered 44007416834 44011611138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_13 : Covered 44011611138 44015805442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_14 : Covered 44015805442 44019999746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_15 : Covered 44019999746 44024194050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
