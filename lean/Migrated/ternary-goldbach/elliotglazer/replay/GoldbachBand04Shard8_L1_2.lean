import GoldbachBand04Common
import GoldbachBand04Shard8_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_16 : Covered 35971130370 35975324674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_17 : Covered 35975324674 35979518978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_18 : Covered 35979518978 35983713282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_19 : Covered 35983713282 35987907586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_20 : Covered 35987907586 35992101890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_21 : Covered 35992101890 35996296194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_22 : Covered 35996296194 36000490498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_23 : Covered 36000490498 36004684802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
