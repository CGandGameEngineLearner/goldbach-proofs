import GoldbachBand03Common
import GoldbachBand03Shard13_L0_8
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_64 : Covered 29193135106 29197329410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_65 : Covered 29197329410 29201523714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_66 : Covered 29201523714 29205718018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_67 : Covered 29205718018 29209912322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_68 : Covered 29209912322 29214106626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_69 : Covered 29214106626 29218300930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_70 : Covered 29218300930 29222495234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_71 : Covered 29222495234 29226689538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
