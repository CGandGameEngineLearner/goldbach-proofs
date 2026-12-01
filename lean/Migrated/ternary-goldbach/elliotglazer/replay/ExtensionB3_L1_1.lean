import ExtensionCommonB
import ExtensionB3_L0_1
namespace SmallGoldbach.ContiguousExtensionB
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_8 : Covered 10973078530 10977272834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_9 : Covered 10977272834 10981467138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_10 : Covered 10981467138 10985661442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_11 : Covered 10985661442 10989855746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_12 : Covered 10989855746 10994050050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_13 : Covered 10994050050 10998244354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_14 : Covered 10998244354 11002438658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_15 : Covered 11002438658 11006632962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ContiguousExtensionB
