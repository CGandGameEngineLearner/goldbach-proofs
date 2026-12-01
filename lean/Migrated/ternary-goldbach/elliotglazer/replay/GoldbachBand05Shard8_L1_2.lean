import GoldbachBand05Common
import GoldbachBand05Shard8_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_16 : Covered 50466644994 50470839298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_17 : Covered 50470839298 50475033602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_18 : Covered 50475033602 50479227906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_19 : Covered 50479227906 50483422210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_20 : Covered 50483422210 50487616514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_21 : Covered 50487616514 50491810818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_22 : Covered 50491810818 50496005122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_23 : Covered 50496005122 50500199426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
