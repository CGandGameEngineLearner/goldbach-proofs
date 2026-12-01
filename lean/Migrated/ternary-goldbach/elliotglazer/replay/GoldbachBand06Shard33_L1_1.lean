import GoldbachBand06Common
import GoldbachBand06Shard33_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr33_8 : Covered 85329699842 85333894146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_9 : Covered 85333894146 85338088450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_10 : Covered 85338088450 85342282754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_11 : Covered 85342282754 85346477058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_12 : Covered 85346477058 85350671362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_13 : Covered 85350671362 85354865666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_14 : Covered 85354865666 85359059970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_15 : Covered 85359059970 85363254274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
