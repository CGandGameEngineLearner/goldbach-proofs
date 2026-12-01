import GoldbachBand06Common
import GoldbachBand06Shard24_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_16 : Covered 80531416066 80535610370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_17 : Covered 80535610370 80539804674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_18 : Covered 80539804674 80543998978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_19 : Covered 80543998978 80548193282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_20 : Covered 80548193282 80552387586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_21 : Covered 80552387586 80556581890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_22 : Covered 80556581890 80560776194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_23 : Covered 80560776194 80564970498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
