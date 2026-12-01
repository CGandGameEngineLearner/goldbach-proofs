import GoldbachBand01Common
import GoldbachBand01Shard7_L0_1
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_8 : Covered 14999610370 15003804674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_9 : Covered 15003804674 15007998978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_10 : Covered 15007998978 15012193282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_11 : Covered 15012193282 15016387586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_12 : Covered 15016387586 15020581890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_13 : Covered 15020581890 15024776194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_14 : Covered 15024776194 15028970498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_15 : Covered 15028970498 15033164802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
