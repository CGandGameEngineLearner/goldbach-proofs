import GoldbachBand05Common
import GoldbachBand05Shard4_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_0 : Covered 48252052482 48256246786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_1 : Covered 48256246786 48260441090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_2 : Covered 48260441090 48264635394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_3 : Covered 48264635394 48268829698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_4 : Covered 48268829698 48273024002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_5 : Covered 48273024002 48277218306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_6 : Covered 48277218306 48281412610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_7 : Covered 48281412610 48285606914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
