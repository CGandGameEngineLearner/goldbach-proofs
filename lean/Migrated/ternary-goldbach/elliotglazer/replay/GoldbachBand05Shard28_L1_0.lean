import GoldbachBand05Common
import GoldbachBand05Shard28_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr28_0 : Covered 61136954370 61141148674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_1 : Covered 61141148674 61145342978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_2 : Covered 61145342978 61149537282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_3 : Covered 61149537282 61153731586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_4 : Covered 61153731586 61157925890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_5 : Covered 61157925890 61162120194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_6 : Covered 61162120194 61166314498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_7 : Covered 61166314498 61170508802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
