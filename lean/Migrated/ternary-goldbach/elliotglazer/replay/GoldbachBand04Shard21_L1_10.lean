import GoldbachBand04Common
import GoldbachBand04Shard21_L0_10
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr21_80 : Covered 43218887682 43223081986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_81 : Covered 43223081986 43227276290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_82 : Covered 43227276290 43231470594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_83 : Covered 43231470594 43235664898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_84 : Covered 43235664898 43239859202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_85 : Covered 43239859202 43244053506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_86 : Covered 43244053506 43248247810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_87 : Covered 43248247810 43252442114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
