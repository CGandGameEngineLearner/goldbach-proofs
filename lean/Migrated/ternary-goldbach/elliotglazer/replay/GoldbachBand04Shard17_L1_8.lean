import GoldbachBand04Common
import GoldbachBand04Shard17_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_64 : Covered 41004295170 41008489474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_65 : Covered 41008489474 41012683778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_66 : Covered 41012683778 41016878082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_67 : Covered 41016878082 41021072386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_68 : Covered 41021072386 41025266690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_69 : Covered 41025266690 41029460994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_70 : Covered 41029460994 41033655298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_71 : Covered 41033655298 41037849602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
