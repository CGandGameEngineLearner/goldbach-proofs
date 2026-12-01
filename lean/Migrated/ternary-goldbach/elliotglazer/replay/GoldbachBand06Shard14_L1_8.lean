import GoldbachBand06Common
import GoldbachBand06Shard14_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_64 : Covered 75364033538 75368227842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_65 : Covered 75368227842 75372422146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_66 : Covered 75372422146 75376616450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_67 : Covered 75376616450 75380810754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_68 : Covered 75380810754 75385005058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_69 : Covered 75385005058 75389199362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_70 : Covered 75389199362 75393393666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_71 : Covered 75393393666 75397587970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
