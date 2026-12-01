import GoldbachBand06Common
import GoldbachBand06Shard25_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_16 : Covered 81068286978 81072481282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_17 : Covered 81072481282 81076675586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_18 : Covered 81076675586 81080869890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_19 : Covered 81080869890 81085064194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_20 : Covered 81085064194 81089258498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_21 : Covered 81089258498 81093452802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_22 : Covered 81093452802 81097647106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_23 : Covered 81097647106 81101841410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
