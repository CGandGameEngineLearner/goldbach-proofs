import GoldbachBand04Common
import GoldbachBand04Shard8_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_8 : Covered 35937575938 35941770242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_9 : Covered 35941770242 35945964546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_10 : Covered 35945964546 35950158850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_11 : Covered 35950158850 35954353154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_12 : Covered 35954353154 35958547458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_13 : Covered 35958547458 35962741762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_14 : Covered 35962741762 35966936066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_15 : Covered 35966936066 35971130370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
