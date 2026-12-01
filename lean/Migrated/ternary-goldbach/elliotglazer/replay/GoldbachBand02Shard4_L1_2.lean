import GoldbachBand02Common
import GoldbachBand02Shard4_L0_2
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_16 : Covered 17717519362 17721713666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_17 : Covered 17721713666 17725907970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_18 : Covered 17725907970 17730102274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_19 : Covered 17730102274 17734296578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_20 : Covered 17734296578 17738490882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_21 : Covered 17738490882 17742685186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_22 : Covered 17742685186 17746879490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_23 : Covered 17746879490 17751073794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
