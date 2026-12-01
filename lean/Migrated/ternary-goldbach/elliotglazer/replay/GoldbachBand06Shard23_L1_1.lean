import GoldbachBand06Common
import GoldbachBand06Shard23_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_8 : Covered 79960990722 79965185026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_9 : Covered 79965185026 79969379330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_10 : Covered 79969379330 79973573634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_11 : Covered 79973573634 79977767938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_12 : Covered 79977767938 79981962242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_13 : Covered 79981962242 79986156546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_14 : Covered 79986156546 79990350850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_15 : Covered 79990350850 79994545154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
