import GoldbachBand05Common
import GoldbachBand05Shard20_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr20_32 : Covered 56976204802 56980399106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_33 : Covered 56980399106 56984593410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_34 : Covered 56984593410 56988787714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_35 : Covered 56988787714 56992982018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_36 : Covered 56992982018 56997176322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_37 : Covered 56997176322 57001370626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_38 : Covered 57001370626 57005564930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_39 : Covered 57005564930 57009759234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
