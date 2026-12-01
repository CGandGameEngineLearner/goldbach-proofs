import GoldbachBand05Common
import GoldbachBand05Shard25_L0_15
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_120 : Covered 60029658114 60033852418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_121 : Covered 60033852418 60038046722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_122 : Covered 60038046722 60042241026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_123 : Covered 60042241026 60046435330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_124 : Covered 60046435330 60050629634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_125 : Covered 60050629634 60054823938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_126 : Covered 60054823938 60059018242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_127 : Covered 60059018242 60063212546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
