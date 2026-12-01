import GoldbachBand05Common
import GoldbachBand05Shard27_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr27_0 : Covered 60600083458 60604277762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r27_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr27_1 : Covered 60604277762 60608472066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r27_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr27_2 : Covered 60608472066 60612666370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r27_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr27_3 : Covered 60612666370 60616860674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r27_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr27_4 : Covered 60616860674 60621054978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r27_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr27_5 : Covered 60621054978 60625249282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r27_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr27_6 : Covered 60625249282 60629443586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r27_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr27_7 : Covered 60629443586 60633637890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r27_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
