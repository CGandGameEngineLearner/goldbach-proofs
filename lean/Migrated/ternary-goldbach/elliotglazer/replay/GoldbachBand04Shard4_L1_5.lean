import GoldbachBand04Common
import GoldbachBand04Shard4_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_40 : Covered 33924310018 33928504322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_41 : Covered 33928504322 33932698626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_42 : Covered 33932698626 33936892930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_43 : Covered 33936892930 33941087234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_44 : Covered 33941087234 33945281538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_45 : Covered 33945281538 33949475842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_46 : Covered 33949475842 33953670146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_47 : Covered 33953670146 33957864450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
