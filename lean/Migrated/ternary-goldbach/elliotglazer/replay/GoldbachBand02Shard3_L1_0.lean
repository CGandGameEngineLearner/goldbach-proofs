import GoldbachBand02Common
import GoldbachBand02Shard3_L0_0
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_0 : Covered 17113539586 17117733890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_1 : Covered 17117733890 17121928194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_2 : Covered 17121928194 17126122498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_3 : Covered 17126122498 17130316802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_4 : Covered 17130316802 17134511106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_5 : Covered 17134511106 17138705410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_6 : Covered 17138705410 17142899714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_7 : Covered 17142899714 17147094018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
