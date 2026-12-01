import GoldbachBand04Common
import GoldbachBand04Shard22_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr22_32 : Covered 43554432002 43558626306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_33 : Covered 43558626306 43562820610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_34 : Covered 43562820610 43567014914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_35 : Covered 43567014914 43571209218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_36 : Covered 43571209218 43575403522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_37 : Covered 43575403522 43579597826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_38 : Covered 43579597826 43583792130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_39 : Covered 43583792130 43587986434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
