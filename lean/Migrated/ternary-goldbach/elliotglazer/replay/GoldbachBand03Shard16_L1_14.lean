import GoldbachBand03Common
import GoldbachBand03Shard16_L0_14
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_112 : Covered 31005074434 31009268738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_113 : Covered 31009268738 31013463042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_113 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_114 : Covered 31013463042 31017657346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_114 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_115 : Covered 31017657346 31021851650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_115 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_116 : Covered 31021851650 31026045954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_116 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_117 : Covered 31026045954 31030240258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_117 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_118 : Covered 31030240258 31034434562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_118 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_119 : Covered 31034434562 31038628866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_119 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
