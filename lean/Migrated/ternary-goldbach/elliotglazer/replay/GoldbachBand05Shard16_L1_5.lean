import GoldbachBand05Common
import GoldbachBand05Shard16_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_40 : Covered 54862275586 54866469890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_41 : Covered 54866469890 54870664194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_42 : Covered 54870664194 54874858498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_43 : Covered 54874858498 54879052802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_44 : Covered 54879052802 54883247106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_45 : Covered 54883247106 54887441410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_46 : Covered 54887441410 54891635714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_47 : Covered 54891635714 54895830018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
