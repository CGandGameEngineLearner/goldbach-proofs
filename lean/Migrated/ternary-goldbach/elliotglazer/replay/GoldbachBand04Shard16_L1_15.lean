import GoldbachBand04Common
import GoldbachBand04Shard16_L0_15
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_120 : Covered 40702305282 40706499586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_121 : Covered 40706499586 40710693890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_122 : Covered 40710693890 40714888194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_123 : Covered 40714888194 40719082498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_124 : Covered 40719082498 40723276802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_125 : Covered 40723276802 40727471106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_126 : Covered 40727471106 40731665410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_127 : Covered 40731665410 40735859714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
