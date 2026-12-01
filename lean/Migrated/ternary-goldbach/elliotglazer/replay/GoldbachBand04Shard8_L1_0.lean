import GoldbachBand04Common
import GoldbachBand04Shard8_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_0 : Covered 35904021506 35908215810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_1 : Covered 35908215810 35912410114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_2 : Covered 35912410114 35916604418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_3 : Covered 35916604418 35920798722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_4 : Covered 35920798722 35924993026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_5 : Covered 35924993026 35929187330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_6 : Covered 35929187330 35933381634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_7 : Covered 35933381634 35937575938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
