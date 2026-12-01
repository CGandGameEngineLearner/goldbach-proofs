import ExtensionCommonB
import ExtensionB1_L0_0
namespace SmallGoldbach.ContiguousExtensionB
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_0 : Covered 10402653186 10406847490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_1 : Covered 10406847490 10411041794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_2 : Covered 10411041794 10415236098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_3 : Covered 10415236098 10419430402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_4 : Covered 10419430402 10423624706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_5 : Covered 10423624706 10427819010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_6 : Covered 10427819010 10432013314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_7 : Covered 10432013314 10436207618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ContiguousExtensionB
