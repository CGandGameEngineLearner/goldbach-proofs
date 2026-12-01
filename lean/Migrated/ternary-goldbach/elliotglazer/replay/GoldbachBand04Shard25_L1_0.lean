import GoldbachBand04Common
import GoldbachBand04Shard25_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_0 : Covered 45030827010 45035021314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_1 : Covered 45035021314 45039215618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_2 : Covered 45039215618 45043409922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_3 : Covered 45043409922 45047604226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_4 : Covered 45047604226 45051798530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_5 : Covered 45051798530 45055992834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_6 : Covered 45055992834 45060187138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_7 : Covered 45060187138 45064381442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
