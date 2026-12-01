import GoldbachBand04Common
import GoldbachBand04Shard3_L0_15
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_120 : Covered 33722983426 33727177730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_121 : Covered 33727177730 33731372034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_122 : Covered 33731372034 33735566338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_123 : Covered 33735566338 33739760642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_124 : Covered 33739760642 33743954946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_125 : Covered 33743954946 33748149250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_126 : Covered 33748149250 33752343554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_127 : Covered 33752343554 33756537858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
