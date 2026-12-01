import GoldbachBand06Common
import GoldbachBand06Shard23_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_0 : Covered 79927436290 79931630594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_1 : Covered 79931630594 79935824898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_2 : Covered 79935824898 79940019202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_3 : Covered 79940019202 79944213506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_4 : Covered 79944213506 79948407810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_5 : Covered 79948407810 79952602114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_6 : Covered 79952602114 79956796418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_7 : Covered 79956796418 79960990722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
