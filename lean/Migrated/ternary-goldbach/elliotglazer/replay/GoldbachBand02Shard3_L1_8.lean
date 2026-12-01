import GoldbachBand02Common
import GoldbachBand02Shard3_L0_8
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_64 : Covered 17381975042 17386169346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_65 : Covered 17386169346 17390363650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_66 : Covered 17390363650 17394557954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_67 : Covered 17394557954 17398752258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_68 : Covered 17398752258 17402946562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_69 : Covered 17402946562 17407140866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_70 : Covered 17407140866 17411335170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_71 : Covered 17411335170 17415529474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
