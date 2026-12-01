import GoldbachBand06Common
import GoldbachBand06Shard1_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_0 : Covered 68116276226 68120470530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_1 : Covered 68120470530 68124664834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_2 : Covered 68124664834 68128859138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_3 : Covered 68128859138 68133053442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_4 : Covered 68133053442 68137247746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_5 : Covered 68137247746 68141442050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_6 : Covered 68141442050 68145636354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_7 : Covered 68145636354 68149830658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
