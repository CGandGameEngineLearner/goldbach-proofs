import GoldbachBand03Common
import GoldbachBand03Shard1_L0_8
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_64 : Covered 22750684162 22754878466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_65 : Covered 22754878466 22759072770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_66 : Covered 22759072770 22763267074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_67 : Covered 22763267074 22767461378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_68 : Covered 22767461378 22771655682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_69 : Covered 22771655682 22775849986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_70 : Covered 22775849986 22780044290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_71 : Covered 22780044290 22784238594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
