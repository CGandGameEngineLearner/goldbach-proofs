import GoldbachBand01Common
import GoldbachBand01Shard6_L0_4
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_32 : Covered 14563402754 14567597058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_33 : Covered 14567597058 14571791362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_34 : Covered 14571791362 14575985666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_35 : Covered 14575985666 14580179970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_36 : Covered 14580179970 14584374274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_37 : Covered 14584374274 14588568578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_38 : Covered 14588568578 14592762882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_39 : Covered 14592762882 14596957186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
