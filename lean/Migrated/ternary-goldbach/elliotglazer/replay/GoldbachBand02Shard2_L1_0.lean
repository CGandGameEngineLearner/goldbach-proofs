import GoldbachBand02Common
import GoldbachBand02Shard2_L0_0
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_0 : Covered 16576668674 16580862978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_1 : Covered 16580862978 16585057282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_2 : Covered 16585057282 16589251586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_3 : Covered 16589251586 16593445890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_4 : Covered 16593445890 16597640194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_5 : Covered 16597640194 16601834498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_6 : Covered 16601834498 16606028802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_7 : Covered 16606028802 16610223106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
