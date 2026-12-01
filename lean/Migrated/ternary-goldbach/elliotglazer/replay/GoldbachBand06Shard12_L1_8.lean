import GoldbachBand06Common
import GoldbachBand06Shard12_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_64 : Covered 74290291714 74294486018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_65 : Covered 74294486018 74298680322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_66 : Covered 74298680322 74302874626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_67 : Covered 74302874626 74307068930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_68 : Covered 74307068930 74311263234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_69 : Covered 74311263234 74315457538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_70 : Covered 74315457538 74319651842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_71 : Covered 74319651842 74323846146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
