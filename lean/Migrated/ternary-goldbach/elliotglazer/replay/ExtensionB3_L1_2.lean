import ExtensionCommonB
import ExtensionB3_L0_2
namespace SmallGoldbach.ContiguousExtensionB
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_16 : Covered 11006632962 11010827266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_17 : Covered 11010827266 11015021570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_18 : Covered 11015021570 11019215874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_19 : Covered 11019215874 11023410178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_20 : Covered 11023410178 11027604482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_21 : Covered 11027604482 11031798786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_22 : Covered 11031798786 11035993090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_23 : Covered 11035993090 11040187394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ContiguousExtensionB
