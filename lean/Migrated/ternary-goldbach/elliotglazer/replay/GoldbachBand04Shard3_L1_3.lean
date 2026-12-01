import GoldbachBand04Common
import GoldbachBand04Shard3_L0_3
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_24 : Covered 33320330242 33324524546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_25 : Covered 33324524546 33328718850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_26 : Covered 33328718850 33332913154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_27 : Covered 33332913154 33337107458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_28 : Covered 33337107458 33341301762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_29 : Covered 33341301762 33345496066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_30 : Covered 33345496066 33349690370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_31 : Covered 33349690370 33353884674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
