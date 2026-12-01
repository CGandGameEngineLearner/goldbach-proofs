import GoldbachBand03Common
import GoldbachBand03Shard6_L0_0
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_0 : Covered 25166603266 25170797570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_1 : Covered 25170797570 25174991874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_2 : Covered 25174991874 25179186178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_3 : Covered 25179186178 25183380482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_4 : Covered 25183380482 25187574786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_5 : Covered 25187574786 25191769090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_6 : Covered 25191769090 25195963394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_7 : Covered 25195963394 25200157698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
