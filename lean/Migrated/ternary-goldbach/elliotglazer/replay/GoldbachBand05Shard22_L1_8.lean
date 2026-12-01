import GoldbachBand05Common
import GoldbachBand05Shard22_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr22_64 : Covered 58184164354 58188358658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_65 : Covered 58188358658 58192552962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_66 : Covered 58192552962 58196747266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_67 : Covered 58196747266 58200941570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_68 : Covered 58200941570 58205135874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_69 : Covered 58205135874 58209330178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_70 : Covered 58209330178 58213524482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_71 : Covered 58213524482 58217718786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
