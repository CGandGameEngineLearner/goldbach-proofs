import GoldbachBand06Common
import GoldbachBand06Shard23_L0_3
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_24 : Covered 80028099586 80032293890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_25 : Covered 80032293890 80036488194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_26 : Covered 80036488194 80040682498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_27 : Covered 80040682498 80044876802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_28 : Covered 80044876802 80049071106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_29 : Covered 80049071106 80053265410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_30 : Covered 80053265410 80057459714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_31 : Covered 80057459714 80061654018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
