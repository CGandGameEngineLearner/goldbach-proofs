import GoldbachBand01Common
import GoldbachBand01Shard4_L0_4
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_32 : Covered 13489660930 13493855234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_33 : Covered 13493855234 13498049538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_34 : Covered 13498049538 13502243842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_35 : Covered 13502243842 13506438146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_36 : Covered 13506438146 13510632450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_37 : Covered 13510632450 13514826754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_38 : Covered 13514826754 13519021058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_39 : Covered 13519021058 13523215362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
