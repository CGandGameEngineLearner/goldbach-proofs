import GoldbachBand04Common
import GoldbachBand04Shard16_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_64 : Covered 40467424258 40471618562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_65 : Covered 40471618562 40475812866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_66 : Covered 40475812866 40480007170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_67 : Covered 40480007170 40484201474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_68 : Covered 40484201474 40488395778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_69 : Covered 40488395778 40492590082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_70 : Covered 40492590082 40496784386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_71 : Covered 40496784386 40500978690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
