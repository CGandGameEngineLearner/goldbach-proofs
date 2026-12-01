import GoldbachBand06Common
import GoldbachBand06Shard5_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_32 : Covered 70397977602 70402171906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_33 : Covered 70402171906 70406366210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_34 : Covered 70406366210 70410560514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_35 : Covered 70410560514 70414754818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_36 : Covered 70414754818 70418949122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_37 : Covered 70418949122 70423143426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_38 : Covered 70423143426 70427337730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_39 : Covered 70427337730 70431532034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
