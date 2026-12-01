import GoldbachBand03Common
import GoldbachBand03Shard16_L0_10
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_80 : Covered 30870856706 30875051010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_81 : Covered 30875051010 30879245314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_82 : Covered 30879245314 30883439618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_83 : Covered 30883439618 30887633922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_84 : Covered 30887633922 30891828226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_85 : Covered 30891828226 30896022530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_86 : Covered 30896022530 30900216834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_87 : Covered 30900216834 30904411138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
