import GoldbachBand05Common
import GoldbachBand05Shard20_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr20_64 : Covered 57110422530 57114616834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_65 : Covered 57114616834 57118811138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_66 : Covered 57118811138 57123005442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_67 : Covered 57123005442 57127199746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_68 : Covered 57127199746 57131394050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_69 : Covered 57131394050 57135588354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_70 : Covered 57135588354 57139782658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_71 : Covered 57139782658 57143976962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
