import GoldbachBand05Common
import GoldbachBand05Shard17_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_32 : Covered 55365592066 55369786370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_33 : Covered 55369786370 55373980674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_34 : Covered 55373980674 55378174978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_35 : Covered 55378174978 55382369282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_36 : Covered 55382369282 55386563586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_37 : Covered 55386563586 55390757890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_38 : Covered 55390757890 55394952194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_39 : Covered 55394952194 55399146498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
