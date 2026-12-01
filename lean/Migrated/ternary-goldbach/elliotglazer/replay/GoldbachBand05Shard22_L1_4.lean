import GoldbachBand05Common
import GoldbachBand05Shard22_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr22_32 : Covered 58049946626 58054140930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_33 : Covered 58054140930 58058335234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_34 : Covered 58058335234 58062529538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_35 : Covered 58062529538 58066723842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_36 : Covered 58066723842 58070918146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_37 : Covered 58070918146 58075112450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_38 : Covered 58075112450 58079306754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_39 : Covered 58079306754 58083501058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
