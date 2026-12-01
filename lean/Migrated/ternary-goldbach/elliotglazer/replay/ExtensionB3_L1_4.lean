import ExtensionCommonB
import ExtensionB3_L0_4
namespace SmallGoldbach.ContiguousExtensionB
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_32 : Covered 11073741826 11077936130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_33 : Covered 11077936130 11082130434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_34 : Covered 11082130434 11086324738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_35 : Covered 11086324738 11090519042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_36 : Covered 11090519042 11094713346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_37 : Covered 11094713346 11098907650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_38 : Covered 11098907650 11103101954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_39 : Covered 11103101954 11107296258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ContiguousExtensionB
