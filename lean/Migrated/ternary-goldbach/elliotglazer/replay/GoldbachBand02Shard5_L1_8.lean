import GoldbachBand02Common
import GoldbachBand02Shard5_L0_8
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_64 : Covered 18455716866 18459911170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_65 : Covered 18459911170 18464105474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_66 : Covered 18464105474 18468299778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_67 : Covered 18468299778 18472494082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_68 : Covered 18472494082 18476688386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_69 : Covered 18476688386 18480882690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_70 : Covered 18480882690 18485076994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_71 : Covered 18485076994 18489271298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
