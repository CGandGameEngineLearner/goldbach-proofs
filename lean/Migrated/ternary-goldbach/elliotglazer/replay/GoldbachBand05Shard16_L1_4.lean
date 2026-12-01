import GoldbachBand05Common
import GoldbachBand05Shard16_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_32 : Covered 54828721154 54832915458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_33 : Covered 54832915458 54837109762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_34 : Covered 54837109762 54841304066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_35 : Covered 54841304066 54845498370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_36 : Covered 54845498370 54849692674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_37 : Covered 54849692674 54853886978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_38 : Covered 54853886978 54858081282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_39 : Covered 54858081282 54862275586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
