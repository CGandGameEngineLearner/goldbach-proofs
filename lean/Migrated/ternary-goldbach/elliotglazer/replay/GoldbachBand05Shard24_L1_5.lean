import GoldbachBand05Common
import GoldbachBand05Shard24_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_40 : Covered 59157242882 59161437186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_41 : Covered 59161437186 59165631490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_42 : Covered 59165631490 59169825794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_43 : Covered 59169825794 59174020098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_44 : Covered 59174020098 59178214402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_45 : Covered 59178214402 59182408706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_46 : Covered 59182408706 59186603010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_47 : Covered 59186603010 59190797314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
