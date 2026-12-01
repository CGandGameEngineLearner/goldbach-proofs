import GoldbachBand05Common
import GoldbachBand05Shard30_L0_3
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_24 : Covered 62311359490 62315553794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_25 : Covered 62315553794 62319748098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_26 : Covered 62319748098 62323942402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_27 : Covered 62323942402 62328136706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_28 : Covered 62328136706 62332331010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_29 : Covered 62332331010 62336525314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_30 : Covered 62336525314 62340719618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_31 : Covered 62340719618 62344913922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
