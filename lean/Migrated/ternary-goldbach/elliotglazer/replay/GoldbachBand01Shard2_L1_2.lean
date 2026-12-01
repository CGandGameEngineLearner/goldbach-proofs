import GoldbachBand01Common
import GoldbachBand01Shard2_L0_2
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_16 : Covered 12348810242 12353004546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_17 : Covered 12353004546 12357198850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_18 : Covered 12357198850 12361393154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_19 : Covered 12361393154 12365587458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_20 : Covered 12365587458 12369781762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_21 : Covered 12369781762 12373976066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_22 : Covered 12373976066 12378170370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_23 : Covered 12378170370 12382364674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
