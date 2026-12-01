import GoldbachBand04Common
import GoldbachBand04Shard24_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_0 : Covered 44493956098 44498150402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_1 : Covered 44498150402 44502344706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_2 : Covered 44502344706 44506539010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_3 : Covered 44506539010 44510733314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_4 : Covered 44510733314 44514927618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_5 : Covered 44514927618 44519121922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_6 : Covered 44519121922 44523316226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_7 : Covered 44523316226 44527510530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
