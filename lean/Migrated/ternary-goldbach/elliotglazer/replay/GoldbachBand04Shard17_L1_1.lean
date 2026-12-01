import GoldbachBand04Common
import GoldbachBand04Shard17_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_8 : Covered 40769414146 40773608450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_9 : Covered 40773608450 40777802754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_10 : Covered 40777802754 40781997058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_11 : Covered 40781997058 40786191362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_12 : Covered 40786191362 40790385666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_13 : Covered 40790385666 40794579970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_14 : Covered 40794579970 40798774274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_15 : Covered 40798774274 40802968578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
