import GoldbachBand06Common
import GoldbachBand06Shard60_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr60_64 : Covered 100060095490 100064289794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_65 : Covered 100064289794 100068484098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_66 : Covered 100068484098 100072678402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_67 : Covered 100072678402 100076872706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_68 : Covered 100076872706 100081067010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_69 : Covered 100081067010 100085261314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_70 : Covered 100085261314 100089455618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_71 : Covered 100089455618 100093649922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
