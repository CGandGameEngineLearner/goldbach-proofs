import GoldbachBand06Common
import GoldbachBand06Shard10_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_64 : Covered 73216549890 73220744194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_65 : Covered 73220744194 73224938498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_66 : Covered 73224938498 73229132802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_67 : Covered 73229132802 73233327106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_68 : Covered 73233327106 73237521410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_69 : Covered 73237521410 73241715714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_70 : Covered 73241715714 73245910018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_71 : Covered 73245910018 73250104322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
