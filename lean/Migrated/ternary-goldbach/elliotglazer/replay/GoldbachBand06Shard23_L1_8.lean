import GoldbachBand06Common
import GoldbachBand06Shard23_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_64 : Covered 80195871746 80200066050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_65 : Covered 80200066050 80204260354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_66 : Covered 80204260354 80208454658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_67 : Covered 80208454658 80212648962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_68 : Covered 80212648962 80216843266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_69 : Covered 80216843266 80221037570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_70 : Covered 80221037570 80225231874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_71 : Covered 80225231874 80229426178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
