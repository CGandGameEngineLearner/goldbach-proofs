import GoldbachBand04Common
import GoldbachBand04Shard16_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_16 : Covered 40266097666 40270291970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_17 : Covered 40270291970 40274486274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_18 : Covered 40274486274 40278680578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_19 : Covered 40278680578 40282874882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_20 : Covered 40282874882 40287069186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_21 : Covered 40287069186 40291263490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_22 : Covered 40291263490 40295457794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_23 : Covered 40295457794 40299652098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
