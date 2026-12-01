import ExtensionCommonB
import ExtensionB2_L0_4
namespace SmallGoldbach.ContiguousExtensionB
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_32 : Covered 10805306370 10809500674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_33 : Covered 10809500674 10813694978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_34 : Covered 10813694978 10817889282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_35 : Covered 10817889282 10822083586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_36 : Covered 10822083586 10826277890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_37 : Covered 10826277890 10830472194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_38 : Covered 10830472194 10834666498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_39 : Covered 10834666498 10838860802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ContiguousExtensionB
