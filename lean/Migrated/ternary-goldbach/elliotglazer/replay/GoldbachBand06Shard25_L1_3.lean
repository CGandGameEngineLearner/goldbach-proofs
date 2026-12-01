import GoldbachBand06Common
import GoldbachBand06Shard25_L0_3
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_24 : Covered 81101841410 81106035714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_25 : Covered 81106035714 81110230018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_26 : Covered 81110230018 81114424322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_27 : Covered 81114424322 81118618626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_28 : Covered 81118618626 81122812930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_29 : Covered 81122812930 81127007234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_30 : Covered 81127007234 81131201538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_31 : Covered 81131201538 81135395842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
