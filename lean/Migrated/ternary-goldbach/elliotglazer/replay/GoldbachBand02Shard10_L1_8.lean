import GoldbachBand02Common
import GoldbachBand02Shard10_L0_8
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_64 : Covered 21140071426 21144265730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_65 : Covered 21144265730 21148460034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_66 : Covered 21148460034 21152654338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_67 : Covered 21152654338 21156848642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_68 : Covered 21156848642 21161042946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_69 : Covered 21161042946 21165237250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_70 : Covered 21165237250 21169431554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_71 : Covered 21169431554 21173625858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
