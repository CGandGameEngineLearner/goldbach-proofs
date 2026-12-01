import GoldbachBand06Common
import GoldbachBand06Shard2_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_40 : Covered 68820919298 68825113602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_41 : Covered 68825113602 68829307906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_42 : Covered 68829307906 68833502210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_43 : Covered 68833502210 68837696514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_44 : Covered 68837696514 68841890818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_45 : Covered 68841890818 68846085122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_46 : Covered 68846085122 68850279426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_47 : Covered 68850279426 68854473730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
