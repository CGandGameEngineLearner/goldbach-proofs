import GoldbachBand06Common
import GoldbachBand06Shard14_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_8 : Covered 75129152514 75133346818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_9 : Covered 75133346818 75137541122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_10 : Covered 75137541122 75141735426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_11 : Covered 75141735426 75145929730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_12 : Covered 75145929730 75150124034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_13 : Covered 75150124034 75154318338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_14 : Covered 75154318338 75158512642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_15 : Covered 75158512642 75162706946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
