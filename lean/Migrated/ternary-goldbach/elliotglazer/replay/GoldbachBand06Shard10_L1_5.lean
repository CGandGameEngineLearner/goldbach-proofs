import GoldbachBand06Common
import GoldbachBand06Shard10_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_40 : Covered 73115886594 73120080898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_41 : Covered 73120080898 73124275202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_42 : Covered 73124275202 73128469506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_43 : Covered 73128469506 73132663810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_44 : Covered 73132663810 73136858114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_45 : Covered 73136858114 73141052418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_46 : Covered 73141052418 73145246722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_47 : Covered 73145246722 73149441026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
