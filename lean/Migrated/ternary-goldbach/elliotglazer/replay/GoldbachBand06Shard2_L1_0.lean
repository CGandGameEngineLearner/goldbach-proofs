import GoldbachBand06Common
import GoldbachBand06Shard2_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_0 : Covered 68653147138 68657341442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_1 : Covered 68657341442 68661535746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_2 : Covered 68661535746 68665730050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_3 : Covered 68665730050 68669924354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_4 : Covered 68669924354 68674118658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_5 : Covered 68674118658 68678312962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_6 : Covered 68678312962 68682507266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_7 : Covered 68682507266 68686701570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
