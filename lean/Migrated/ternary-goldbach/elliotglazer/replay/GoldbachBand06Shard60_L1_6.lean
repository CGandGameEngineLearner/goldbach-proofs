import GoldbachBand06Common
import GoldbachBand06Shard60_L0_6
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr60_48 : Covered 99992986626 99997180930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_48 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_49 : Covered 99997180930 100001375234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_49 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_50 : Covered 100001375234 100005569538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_50 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_51 : Covered 100005569538 100009763842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_51 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_52 : Covered 100009763842 100013958146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_52 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_53 : Covered 100013958146 100018152450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_53 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_54 : Covered 100018152450 100022346754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_54 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_55 : Covered 100022346754 100026541058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_55 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
