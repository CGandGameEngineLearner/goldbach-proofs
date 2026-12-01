import GoldbachBand06Common
import GoldbachBand06Shard25_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_8 : Covered 81034732546 81038926850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_9 : Covered 81038926850 81043121154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_10 : Covered 81043121154 81047315458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_11 : Covered 81047315458 81051509762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_12 : Covered 81051509762 81055704066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_13 : Covered 81055704066 81059898370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_14 : Covered 81059898370 81064092674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_15 : Covered 81064092674 81068286978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
