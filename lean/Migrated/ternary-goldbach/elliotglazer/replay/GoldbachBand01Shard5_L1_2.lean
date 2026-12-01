import GoldbachBand01Common
import GoldbachBand01Shard5_L0_2
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_16 : Covered 13959422978 13963617282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_17 : Covered 13963617282 13967811586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_18 : Covered 13967811586 13972005890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_19 : Covered 13972005890 13976200194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_20 : Covered 13976200194 13980394498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_21 : Covered 13980394498 13984588802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_22 : Covered 13984588802 13988783106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_23 : Covered 13988783106 13992977410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
