import GoldbachBand06Common
import GoldbachBand06Shard25_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_0 : Covered 81001178114 81005372418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_1 : Covered 81005372418 81009566722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_2 : Covered 81009566722 81013761026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_3 : Covered 81013761026 81017955330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_4 : Covered 81017955330 81022149634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_5 : Covered 81022149634 81026343938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_6 : Covered 81026343938 81030538242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_7 : Covered 81030538242 81034732546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
