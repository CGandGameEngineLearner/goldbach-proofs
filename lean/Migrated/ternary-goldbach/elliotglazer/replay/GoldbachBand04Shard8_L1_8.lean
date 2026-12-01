import GoldbachBand04Common
import GoldbachBand04Shard8_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_64 : Covered 36172456962 36176651266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_65 : Covered 36176651266 36180845570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_66 : Covered 36180845570 36185039874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_67 : Covered 36185039874 36189234178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_68 : Covered 36189234178 36193428482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_69 : Covered 36193428482 36197622786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_70 : Covered 36197622786 36201817090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_71 : Covered 36201817090 36206011394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
