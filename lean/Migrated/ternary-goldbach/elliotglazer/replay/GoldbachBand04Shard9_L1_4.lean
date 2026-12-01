import GoldbachBand04Common
import GoldbachBand04Shard9_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_32 : Covered 36575110146 36579304450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_33 : Covered 36579304450 36583498754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_34 : Covered 36583498754 36587693058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_35 : Covered 36587693058 36591887362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_36 : Covered 36591887362 36596081666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_37 : Covered 36596081666 36600275970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_38 : Covered 36600275970 36604470274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_39 : Covered 36604470274 36608664578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
