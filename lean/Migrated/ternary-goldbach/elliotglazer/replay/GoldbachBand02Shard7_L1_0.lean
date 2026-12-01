import GoldbachBand02Common
import GoldbachBand02Shard7_L0_0
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_0 : Covered 19261023234 19265217538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_1 : Covered 19265217538 19269411842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_2 : Covered 19269411842 19273606146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_3 : Covered 19273606146 19277800450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_4 : Covered 19277800450 19281994754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_5 : Covered 19281994754 19286189058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_6 : Covered 19286189058 19290383362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_7 : Covered 19290383362 19294577666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
