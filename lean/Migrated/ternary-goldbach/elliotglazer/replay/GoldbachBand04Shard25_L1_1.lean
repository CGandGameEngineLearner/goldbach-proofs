import GoldbachBand04Common
import GoldbachBand04Shard25_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_8 : Covered 45064381442 45068575746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_9 : Covered 45068575746 45072770050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_10 : Covered 45072770050 45076964354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_11 : Covered 45076964354 45081158658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_12 : Covered 45081158658 45085352962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_13 : Covered 45085352962 45089547266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_14 : Covered 45089547266 45093741570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_15 : Covered 45093741570 45097935874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
