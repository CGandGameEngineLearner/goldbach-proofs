import GoldbachBand05Common
import GoldbachBand05Shard24_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_80 : Covered 59325015042 59329209346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_81 : Covered 59329209346 59333403650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_82 : Covered 59333403650 59337597954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_83 : Covered 59337597954 59341792258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_84 : Covered 59341792258 59345986562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_85 : Covered 59345986562 59350180866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_86 : Covered 59350180866 59354375170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_87 : Covered 59354375170 59358569474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
