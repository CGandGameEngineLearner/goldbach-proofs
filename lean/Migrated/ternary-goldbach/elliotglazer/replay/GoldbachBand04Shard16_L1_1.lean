import GoldbachBand04Common
import GoldbachBand04Shard16_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_8 : Covered 40232543234 40236737538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_9 : Covered 40236737538 40240931842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_10 : Covered 40240931842 40245126146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_11 : Covered 40245126146 40249320450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_12 : Covered 40249320450 40253514754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_13 : Covered 40253514754 40257709058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_14 : Covered 40257709058 40261903362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_15 : Covered 40261903362 40266097666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
