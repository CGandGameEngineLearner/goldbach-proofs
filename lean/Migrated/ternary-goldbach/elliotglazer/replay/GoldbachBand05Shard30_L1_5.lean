import GoldbachBand05Common
import GoldbachBand05Shard30_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_40 : Covered 62378468354 62382662658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_41 : Covered 62382662658 62386856962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_42 : Covered 62386856962 62391051266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_43 : Covered 62391051266 62395245570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_44 : Covered 62395245570 62399439874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_45 : Covered 62399439874 62403634178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_46 : Covered 62403634178 62407828482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_47 : Covered 62407828482 62412022786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
