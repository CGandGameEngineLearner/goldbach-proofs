import GoldbachBand06Common
import GoldbachBand06Shard8_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_64 : Covered 72142808066 72147002370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_65 : Covered 72147002370 72151196674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_66 : Covered 72151196674 72155390978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_67 : Covered 72155390978 72159585282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_68 : Covered 72159585282 72163779586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_69 : Covered 72163779586 72167973890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_70 : Covered 72167973890 72172168194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_71 : Covered 72172168194 72176362498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
