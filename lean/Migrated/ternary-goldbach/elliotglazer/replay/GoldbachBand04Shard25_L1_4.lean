import GoldbachBand04Common
import GoldbachBand04Shard25_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_32 : Covered 45165044738 45169239042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_33 : Covered 45169239042 45173433346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_34 : Covered 45173433346 45177627650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_35 : Covered 45177627650 45181821954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_36 : Covered 45181821954 45186016258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_37 : Covered 45186016258 45190210562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_38 : Covered 45190210562 45194404866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_39 : Covered 45194404866 45198599170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
