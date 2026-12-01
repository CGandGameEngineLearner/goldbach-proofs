import GoldbachBand05Common
import GoldbachBand05Shard19_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr19_32 : Covered 56439333890 56443528194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_33 : Covered 56443528194 56447722498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_34 : Covered 56447722498 56451916802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_35 : Covered 56451916802 56456111106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_36 : Covered 56456111106 56460305410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_37 : Covered 56460305410 56464499714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_38 : Covered 56464499714 56468694018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_39 : Covered 56468694018 56472888322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
