import GoldbachBand06Common
import GoldbachBand06Shard42_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr42_32 : Covered 90262201346 90266395650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_33 : Covered 90266395650 90270589954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_34 : Covered 90270589954 90274784258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_35 : Covered 90274784258 90278978562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_36 : Covered 90278978562 90283172866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_37 : Covered 90283172866 90287367170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_38 : Covered 90287367170 90291561474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_39 : Covered 90291561474 90295755778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
