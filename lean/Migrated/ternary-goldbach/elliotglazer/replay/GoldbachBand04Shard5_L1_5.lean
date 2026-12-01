import GoldbachBand04Common
import GoldbachBand04Shard5_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_40 : Covered 34461180930 34465375234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_41 : Covered 34465375234 34469569538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_42 : Covered 34469569538 34473763842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_43 : Covered 34473763842 34477958146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_44 : Covered 34477958146 34482152450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_45 : Covered 34482152450 34486346754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_46 : Covered 34486346754 34490541058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_47 : Covered 34490541058 34494735362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
