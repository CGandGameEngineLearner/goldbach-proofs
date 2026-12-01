import GoldbachBand04Common
import GoldbachBand04Shard15_L0_3
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_24 : Covered 39762781186 39766975490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_25 : Covered 39766975490 39771169794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_26 : Covered 39771169794 39775364098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_27 : Covered 39775364098 39779558402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_28 : Covered 39779558402 39783752706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_29 : Covered 39783752706 39787947010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_30 : Covered 39787947010 39792141314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_31 : Covered 39792141314 39796335618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
