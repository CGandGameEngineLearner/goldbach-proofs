import GoldbachBand02Common
import GoldbachBand02Shard8_L0_8
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_64 : Covered 20066329602 20070523906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_65 : Covered 20070523906 20074718210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_66 : Covered 20074718210 20078912514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_67 : Covered 20078912514 20083106818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_68 : Covered 20083106818 20087301122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_69 : Covered 20087301122 20091495426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_70 : Covered 20091495426 20095689730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_71 : Covered 20095689730 20099884034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
