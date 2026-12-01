import GoldbachBand04Common
import GoldbachBand04Shard23_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_16 : Covered 44024194050 44028388354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_17 : Covered 44028388354 44032582658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_18 : Covered 44032582658 44036776962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_19 : Covered 44036776962 44040971266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_20 : Covered 44040971266 44045165570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_21 : Covered 44045165570 44049359874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_22 : Covered 44049359874 44053554178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_23 : Covered 44053554178 44057748482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
