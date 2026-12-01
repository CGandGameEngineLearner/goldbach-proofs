import GoldbachBand04Common
import GoldbachBand04Shard9_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_40 : Covered 36608664578 36612858882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_41 : Covered 36612858882 36617053186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_42 : Covered 36617053186 36621247490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_43 : Covered 36621247490 36625441794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_44 : Covered 36625441794 36629636098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_45 : Covered 36629636098 36633830402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_46 : Covered 36633830402 36638024706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_47 : Covered 36638024706 36642219010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
