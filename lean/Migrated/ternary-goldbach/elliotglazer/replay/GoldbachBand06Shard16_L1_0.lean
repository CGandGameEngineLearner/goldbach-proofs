import GoldbachBand06Common
import GoldbachBand06Shard16_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_0 : Covered 76169339906 76173534210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_1 : Covered 76173534210 76177728514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_2 : Covered 76177728514 76181922818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_3 : Covered 76181922818 76186117122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_4 : Covered 76186117122 76190311426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_5 : Covered 76190311426 76194505730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_6 : Covered 76194505730 76198700034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_7 : Covered 76198700034 76202894338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
