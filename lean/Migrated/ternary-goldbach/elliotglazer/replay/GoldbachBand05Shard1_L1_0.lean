import GoldbachBand05Common
import GoldbachBand05Shard1_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_0 : Covered 46641439746 46645634050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_1 : Covered 46645634050 46649828354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_2 : Covered 46649828354 46654022658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_3 : Covered 46654022658 46658216962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_4 : Covered 46658216962 46662411266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_5 : Covered 46662411266 46666605570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_6 : Covered 46666605570 46670799874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_7 : Covered 46670799874 46674994178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
