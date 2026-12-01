import GoldbachBand05Common
import GoldbachBand05Shard29_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr29_0 : Covered 61673825282 61678019586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_1 : Covered 61678019586 61682213890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_2 : Covered 61682213890 61686408194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_3 : Covered 61686408194 61690602498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_4 : Covered 61690602498 61694796802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_5 : Covered 61694796802 61698991106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_6 : Covered 61698991106 61703185410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_7 : Covered 61703185410 61707379714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
