import GoldbachBand02Common
import GoldbachBand02Shard4_L0_8
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_64 : Covered 17918845954 17923040258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_65 : Covered 17923040258 17927234562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_66 : Covered 17927234562 17931428866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_67 : Covered 17931428866 17935623170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_68 : Covered 17935623170 17939817474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_69 : Covered 17939817474 17944011778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_70 : Covered 17944011778 17948206082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_71 : Covered 17948206082 17952400386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
