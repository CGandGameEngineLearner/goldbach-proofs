import ExtensionCommonB
import ExtensionB1_L0_4
namespace SmallGoldbach.ContiguousExtensionB
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_32 : Covered 10536870914 10541065218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_33 : Covered 10541065218 10545259522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_34 : Covered 10545259522 10549453826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_35 : Covered 10549453826 10553648130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_36 : Covered 10553648130 10557842434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_37 : Covered 10557842434 10562036738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_38 : Covered 10562036738 10566231042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_39 : Covered 10566231042 10570425346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ContiguousExtensionB
