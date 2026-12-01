import GoldbachBand06Common
import GoldbachBand06Shard23_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_16 : Covered 79994545154 79998739458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_17 : Covered 79998739458 80002933762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_18 : Covered 80002933762 80007128066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_19 : Covered 80007128066 80011322370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_20 : Covered 80011322370 80015516674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_21 : Covered 80015516674 80019710978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_22 : Covered 80019710978 80023905282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_23 : Covered 80023905282 80028099586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
