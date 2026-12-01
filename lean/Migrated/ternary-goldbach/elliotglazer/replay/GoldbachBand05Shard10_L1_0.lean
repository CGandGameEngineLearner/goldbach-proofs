import GoldbachBand05Common
import GoldbachBand05Shard10_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_0 : Covered 51473277954 51477472258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_1 : Covered 51477472258 51481666562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_2 : Covered 51481666562 51485860866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_3 : Covered 51485860866 51490055170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_4 : Covered 51490055170 51494249474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_5 : Covered 51494249474 51498443778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_6 : Covered 51498443778 51502638082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_7 : Covered 51502638082 51506832386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
