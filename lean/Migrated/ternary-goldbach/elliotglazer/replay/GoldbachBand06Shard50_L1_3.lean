import GoldbachBand06Common
import GoldbachBand06Shard50_L0_3
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr50_24 : Covered 94523614210 94527808514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_25 : Covered 94527808514 94532002818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_26 : Covered 94532002818 94536197122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_27 : Covered 94536197122 94540391426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_28 : Covered 94540391426 94544585730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_29 : Covered 94544585730 94548780034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_30 : Covered 94548780034 94552974338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_31 : Covered 94552974338 94557168642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
