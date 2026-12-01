import GoldbachBand03Common
import GoldbachBand03Shard8_L0_1
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_8 : Covered 26273899522 26278093826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_9 : Covered 26278093826 26282288130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_10 : Covered 26282288130 26286482434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_11 : Covered 26286482434 26290676738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_12 : Covered 26290676738 26294871042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_13 : Covered 26294871042 26299065346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_14 : Covered 26299065346 26303259650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_15 : Covered 26303259650 26307453954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
