import GoldbachBand02Common
import GoldbachBand02Shard2_L0_15
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_120 : Covered 17079985154 17084179458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_121 : Covered 17084179458 17088373762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_122 : Covered 17088373762 17092568066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_123 : Covered 17092568066 17096762370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_124 : Covered 17096762370 17100956674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_125 : Covered 17100956674 17105150978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_126 : Covered 17105150978 17109345282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_127 : Covered 17109345282 17113539586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
