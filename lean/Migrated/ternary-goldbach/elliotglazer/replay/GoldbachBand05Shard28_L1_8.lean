import GoldbachBand05Common
import GoldbachBand05Shard28_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr28_64 : Covered 61405389826 61409584130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_65 : Covered 61409584130 61413778434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_66 : Covered 61413778434 61417972738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_67 : Covered 61417972738 61422167042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_68 : Covered 61422167042 61426361346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_69 : Covered 61426361346 61430555650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_70 : Covered 61430555650 61434749954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_71 : Covered 61434749954 61438944258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
