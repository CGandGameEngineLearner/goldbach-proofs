import GoldbachBand06Common
import GoldbachBand06Shard25_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_40 : Covered 81168950274 81173144578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_41 : Covered 81173144578 81177338882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_42 : Covered 81177338882 81181533186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_43 : Covered 81181533186 81185727490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_44 : Covered 81185727490 81189921794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_45 : Covered 81189921794 81194116098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_46 : Covered 81194116098 81198310402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_47 : Covered 81198310402 81202504706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
