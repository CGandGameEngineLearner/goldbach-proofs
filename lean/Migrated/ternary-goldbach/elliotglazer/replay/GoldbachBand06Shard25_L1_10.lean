import GoldbachBand06Common
import GoldbachBand06Shard25_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_80 : Covered 81336722434 81340916738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_81 : Covered 81340916738 81345111042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_82 : Covered 81345111042 81349305346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_83 : Covered 81349305346 81353499650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_84 : Covered 81353499650 81357693954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_85 : Covered 81357693954 81361888258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_86 : Covered 81361888258 81366082562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_87 : Covered 81366082562 81370276866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
