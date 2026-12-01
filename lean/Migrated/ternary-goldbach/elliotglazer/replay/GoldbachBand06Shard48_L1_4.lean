import GoldbachBand06Common
import GoldbachBand06Shard48_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr48_32 : Covered 93483426818 93487621122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_33 : Covered 93487621122 93491815426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_34 : Covered 93491815426 93496009730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_35 : Covered 93496009730 93500204034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_36 : Covered 93500204034 93504398338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_37 : Covered 93504398338 93508592642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_38 : Covered 93508592642 93512786946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_39 : Covered 93512786946 93516981250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
