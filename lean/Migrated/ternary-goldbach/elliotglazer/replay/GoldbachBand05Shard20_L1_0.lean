import GoldbachBand05Common
import GoldbachBand05Shard20_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr20_0 : Covered 56841987074 56846181378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_1 : Covered 56846181378 56850375682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_2 : Covered 56850375682 56854569986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_3 : Covered 56854569986 56858764290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_4 : Covered 56858764290 56862958594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_5 : Covered 56862958594 56867152898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_6 : Covered 56867152898 56871347202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_7 : Covered 56871347202 56875541506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
