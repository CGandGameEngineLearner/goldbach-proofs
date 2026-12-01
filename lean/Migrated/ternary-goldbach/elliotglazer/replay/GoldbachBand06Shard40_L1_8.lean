import GoldbachBand06Common
import GoldbachBand06Shard40_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr40_64 : Covered 89322677250 89326871554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_65 : Covered 89326871554 89331065858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_66 : Covered 89331065858 89335260162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_67 : Covered 89335260162 89339454466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_68 : Covered 89339454466 89343648770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_69 : Covered 89343648770 89347843074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_70 : Covered 89347843074 89352037378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_71 : Covered 89352037378 89356231682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
