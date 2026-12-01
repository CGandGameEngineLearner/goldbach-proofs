import GoldbachBand06Common
import GoldbachBand06Shard23_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_40 : Covered 80095208450 80099402754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_41 : Covered 80099402754 80103597058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_42 : Covered 80103597058 80107791362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_43 : Covered 80107791362 80111985666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_44 : Covered 80111985666 80116179970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_45 : Covered 80116179970 80120374274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_46 : Covered 80120374274 80124568578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_47 : Covered 80124568578 80128762882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
