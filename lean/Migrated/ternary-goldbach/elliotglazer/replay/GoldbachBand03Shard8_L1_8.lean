import GoldbachBand03Common
import GoldbachBand03Shard8_L0_8
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_64 : Covered 26508780546 26512974850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_65 : Covered 26512974850 26517169154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_66 : Covered 26517169154 26521363458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_67 : Covered 26521363458 26525557762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_68 : Covered 26525557762 26529752066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_69 : Covered 26529752066 26533946370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_70 : Covered 26533946370 26538140674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_71 : Covered 26538140674 26542334978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
