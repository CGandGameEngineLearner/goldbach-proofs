import GoldbachBand03Common
import GoldbachBand03Shard7_L0_1
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_8 : Covered 25737028610 25741222914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_9 : Covered 25741222914 25745417218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_10 : Covered 25745417218 25749611522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_11 : Covered 25749611522 25753805826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_12 : Covered 25753805826 25758000130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_13 : Covered 25758000130 25762194434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_14 : Covered 25762194434 25766388738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_15 : Covered 25766388738 25770583042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
