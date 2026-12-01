import GoldbachBand06Common
import GoldbachBand06Shard3_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_0 : Covered 69190018050 69194212354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_1 : Covered 69194212354 69198406658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_2 : Covered 69198406658 69202600962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_3 : Covered 69202600962 69206795266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_4 : Covered 69206795266 69210989570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_5 : Covered 69210989570 69215183874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_6 : Covered 69215183874 69219378178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_7 : Covered 69219378178 69223572482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
