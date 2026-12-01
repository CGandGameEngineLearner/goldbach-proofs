import GoldbachBand05Common
import GoldbachBand05Shard33_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr33_64 : Covered 64089744386 64093938690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_65 : Covered 64093938690 64098132994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_66 : Covered 64098132994 64102327298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_67 : Covered 64102327298 64106521602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_68 : Covered 64106521602 64110715906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_69 : Covered 64110715906 64114910210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_70 : Covered 64114910210 64119104514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_71 : Covered 64119104514 64123298818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
