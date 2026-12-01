import GoldbachBand01Common
import GoldbachBand01Shard7_L0_4
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_32 : Covered 15100273666 15104467970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_33 : Covered 15104467970 15108662274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_34 : Covered 15108662274 15112856578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_35 : Covered 15112856578 15117050882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_36 : Covered 15117050882 15121245186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_37 : Covered 15121245186 15125439490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_38 : Covered 15125439490 15129633794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_39 : Covered 15129633794 15133828098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
