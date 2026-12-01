import GoldbachBand03Common
import GoldbachBand03Shard10_L0_5
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_40 : Covered 27481859074 27486053378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_41 : Covered 27486053378 27490247682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_42 : Covered 27490247682 27494441986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_43 : Covered 27494441986 27498636290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_44 : Covered 27498636290 27502830594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_45 : Covered 27502830594 27507024898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_46 : Covered 27507024898 27511219202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_47 : Covered 27511219202 27515413506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
