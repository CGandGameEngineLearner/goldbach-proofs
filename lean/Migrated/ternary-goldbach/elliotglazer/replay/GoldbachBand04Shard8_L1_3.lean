import GoldbachBand04Common
import GoldbachBand04Shard8_L0_3
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_24 : Covered 36004684802 36008879106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_25 : Covered 36008879106 36013073410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_26 : Covered 36013073410 36017267714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_27 : Covered 36017267714 36021462018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_28 : Covered 36021462018 36025656322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_29 : Covered 36025656322 36029850626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_30 : Covered 36029850626 36034044930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_31 : Covered 36034044930 36038239234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
