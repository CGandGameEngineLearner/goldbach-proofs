import GoldbachBand06Common
import GoldbachBand06Shard52_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr52_64 : Covered 95765128194 95769322498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_65 : Covered 95769322498 95773516802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_66 : Covered 95773516802 95777711106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_67 : Covered 95777711106 95781905410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_68 : Covered 95781905410 95786099714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_69 : Covered 95786099714 95790294018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_70 : Covered 95790294018 95794488322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_71 : Covered 95794488322 95798682626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
