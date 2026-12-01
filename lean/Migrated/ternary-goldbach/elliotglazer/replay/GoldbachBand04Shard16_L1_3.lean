import GoldbachBand04Common
import GoldbachBand04Shard16_L0_3
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_24 : Covered 40299652098 40303846402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_25 : Covered 40303846402 40308040706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_26 : Covered 40308040706 40312235010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_27 : Covered 40312235010 40316429314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_28 : Covered 40316429314 40320623618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_29 : Covered 40320623618 40324817922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_30 : Covered 40324817922 40329012226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_31 : Covered 40329012226 40333206530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
