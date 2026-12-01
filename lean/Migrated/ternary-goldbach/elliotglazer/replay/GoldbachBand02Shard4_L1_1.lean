import GoldbachBand02Common
import GoldbachBand02Shard4_L0_1
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_8 : Covered 17683964930 17688159234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_9 : Covered 17688159234 17692353538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_10 : Covered 17692353538 17696547842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_11 : Covered 17696547842 17700742146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_12 : Covered 17700742146 17704936450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_13 : Covered 17704936450 17709130754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_14 : Covered 17709130754 17713325058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_15 : Covered 17713325058 17717519362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
