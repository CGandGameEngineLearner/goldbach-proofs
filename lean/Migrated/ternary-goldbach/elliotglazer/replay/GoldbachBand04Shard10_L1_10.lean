import GoldbachBand04Common
import GoldbachBand04Shard10_L0_10
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_80 : Covered 37313307650 37317501954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_81 : Covered 37317501954 37321696258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_82 : Covered 37321696258 37325890562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_83 : Covered 37325890562 37330084866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_84 : Covered 37330084866 37334279170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_85 : Covered 37334279170 37338473474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_86 : Covered 37338473474 37342667778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_87 : Covered 37342667778 37346862082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
