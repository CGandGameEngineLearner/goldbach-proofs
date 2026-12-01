import GoldbachBand06Common
import GoldbachBand06Shard28_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr28_8 : Covered 82645345282 82649539586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_9 : Covered 82649539586 82653733890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_10 : Covered 82653733890 82657928194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_11 : Covered 82657928194 82662122498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_12 : Covered 82662122498 82666316802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_13 : Covered 82666316802 82670511106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_14 : Covered 82670511106 82674705410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_15 : Covered 82674705410 82678899714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
