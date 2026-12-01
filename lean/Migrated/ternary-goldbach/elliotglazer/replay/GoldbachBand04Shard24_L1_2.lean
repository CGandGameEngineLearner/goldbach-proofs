import GoldbachBand04Common
import GoldbachBand04Shard24_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_16 : Covered 44561064962 44565259266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_17 : Covered 44565259266 44569453570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_18 : Covered 44569453570 44573647874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_19 : Covered 44573647874 44577842178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_20 : Covered 44577842178 44582036482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_21 : Covered 44582036482 44586230786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_22 : Covered 44586230786 44590425090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_23 : Covered 44590425090 44594619394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
