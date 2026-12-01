import ExtensionCommon
import Extension1_L0_0
namespace SmallGoldbach.ContiguousExtension
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_0 : Covered 10067108866 10071303170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_1 : Covered 10071303170 10075497474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_2 : Covered 10075497474 10079691778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_3 : Covered 10079691778 10083886082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_4 : Covered 10083886082 10088080386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_5 : Covered 10088080386 10092274690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_6 : Covered 10092274690 10096468994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_7 : Covered 10096468994 10100663298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ContiguousExtension
