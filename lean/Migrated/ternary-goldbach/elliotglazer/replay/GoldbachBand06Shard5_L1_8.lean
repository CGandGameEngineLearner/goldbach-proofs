import GoldbachBand06Common
import GoldbachBand06Shard5_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_64 : Covered 70532195330 70536389634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_65 : Covered 70536389634 70540583938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_66 : Covered 70540583938 70544778242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_67 : Covered 70544778242 70548972546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_68 : Covered 70548972546 70553166850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_69 : Covered 70553166850 70557361154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_70 : Covered 70557361154 70561555458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_71 : Covered 70561555458 70565749762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
