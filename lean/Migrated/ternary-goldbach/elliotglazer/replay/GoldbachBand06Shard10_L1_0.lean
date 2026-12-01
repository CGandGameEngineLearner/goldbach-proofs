import GoldbachBand06Common
import GoldbachBand06Shard10_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_0 : Covered 72948114434 72952308738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_1 : Covered 72952308738 72956503042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_2 : Covered 72956503042 72960697346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_3 : Covered 72960697346 72964891650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_4 : Covered 72964891650 72969085954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_5 : Covered 72969085954 72973280258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_6 : Covered 72973280258 72977474562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_7 : Covered 72977474562 72981668866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
