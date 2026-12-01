import ExtensionCommon
import Extension1_L0_1
namespace SmallGoldbach.ContiguousExtension
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_8 : Covered 10100663298 10104857602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_9 : Covered 10104857602 10109051906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_10 : Covered 10109051906 10113246210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_11 : Covered 10113246210 10117440514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_12 : Covered 10117440514 10121634818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_13 : Covered 10121634818 10125829122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_14 : Covered 10125829122 10130023426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_15 : Covered 10130023426 10134217730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ContiguousExtension
