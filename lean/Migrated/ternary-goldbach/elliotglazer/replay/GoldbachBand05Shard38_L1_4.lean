import GoldbachBand05Common
import GoldbachBand05Shard38_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr38_32 : Covered 66639881218 66644075522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_33 : Covered 66644075522 66648269826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_34 : Covered 66648269826 66652464130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_35 : Covered 66652464130 66656658434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_36 : Covered 66656658434 66660852738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_37 : Covered 66660852738 66665047042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_38 : Covered 66665047042 66669241346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_39 : Covered 66669241346 66673435650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
