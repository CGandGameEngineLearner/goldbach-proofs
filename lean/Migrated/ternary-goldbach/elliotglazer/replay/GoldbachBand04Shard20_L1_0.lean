import GoldbachBand04Common
import GoldbachBand04Shard20_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr20_0 : Covered 42346472450 42350666754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_1 : Covered 42350666754 42354861058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_2 : Covered 42354861058 42359055362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_3 : Covered 42359055362 42363249666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_4 : Covered 42363249666 42367443970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_5 : Covered 42367443970 42371638274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_6 : Covered 42371638274 42375832578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_7 : Covered 42375832578 42380026882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
