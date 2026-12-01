import GoldbachBand05Common
import GoldbachBand05Shard24_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_16 : Covered 59056579586 59060773890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_17 : Covered 59060773890 59064968194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_18 : Covered 59064968194 59069162498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_19 : Covered 59069162498 59073356802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_20 : Covered 59073356802 59077551106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_21 : Covered 59077551106 59081745410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_22 : Covered 59081745410 59085939714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_23 : Covered 59085939714 59090134018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
