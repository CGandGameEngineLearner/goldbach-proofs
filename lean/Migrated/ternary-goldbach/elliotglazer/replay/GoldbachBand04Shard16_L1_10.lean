import GoldbachBand04Common
import GoldbachBand04Shard16_L0_10
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_80 : Covered 40534533122 40538727426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_81 : Covered 40538727426 40542921730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_82 : Covered 40542921730 40547116034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_83 : Covered 40547116034 40551310338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_84 : Covered 40551310338 40555504642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_85 : Covered 40555504642 40559698946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_86 : Covered 40559698946 40563893250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_87 : Covered 40563893250 40568087554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
