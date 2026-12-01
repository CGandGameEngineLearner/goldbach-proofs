import GoldbachBand03Common
import GoldbachBand03Shard16_L0_8
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_64 : Covered 30803747842 30807942146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_65 : Covered 30807942146 30812136450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_66 : Covered 30812136450 30816330754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_67 : Covered 30816330754 30820525058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_68 : Covered 30820525058 30824719362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_69 : Covered 30824719362 30828913666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_70 : Covered 30828913666 30833107970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_71 : Covered 30833107970 30837302274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
