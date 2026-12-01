import GoldbachBand03Common
import GoldbachBand03Shard15_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_32 : Covered 30132659202 30136853506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_33 : Covered 30136853506 30141047810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_34 : Covered 30141047810 30145242114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_35 : Covered 30145242114 30149436418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_36 : Covered 30149436418 30153630722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_37 : Covered 30153630722 30157825026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_38 : Covered 30157825026 30162019330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_39 : Covered 30162019330 30166213634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
