import GoldbachBand04Common
import GoldbachBand04Shard15_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_0 : Covered 39662117890 39666312194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_1 : Covered 39666312194 39670506498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_2 : Covered 39670506498 39674700802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_3 : Covered 39674700802 39678895106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_4 : Covered 39678895106 39683089410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_5 : Covered 39683089410 39687283714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_6 : Covered 39687283714 39691478018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_7 : Covered 39691478018 39695672322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
