import GoldbachBand05Common
import GoldbachBand05Shard36_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr36_32 : Covered 65566139394 65570333698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_33 : Covered 65570333698 65574528002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_34 : Covered 65574528002 65578722306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_35 : Covered 65578722306 65582916610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_36 : Covered 65582916610 65587110914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_37 : Covered 65587110914 65591305218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_38 : Covered 65591305218 65595499522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_39 : Covered 65595499522 65599693826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
