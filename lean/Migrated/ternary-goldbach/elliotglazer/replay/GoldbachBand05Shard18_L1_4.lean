import GoldbachBand05Common
import GoldbachBand05Shard18_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_32 : Covered 55902462978 55906657282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_33 : Covered 55906657282 55910851586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_34 : Covered 55910851586 55915045890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_35 : Covered 55915045890 55919240194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_36 : Covered 55919240194 55923434498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_37 : Covered 55923434498 55927628802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_38 : Covered 55927628802 55931823106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_39 : Covered 55931823106 55936017410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
