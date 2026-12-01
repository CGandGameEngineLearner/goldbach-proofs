import GoldbachBand03Common
import GoldbachBand03Shard16_L0_1
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_8 : Covered 30568866818 30573061122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_9 : Covered 30573061122 30577255426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_10 : Covered 30577255426 30581449730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_11 : Covered 30581449730 30585644034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_12 : Covered 30585644034 30589838338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_13 : Covered 30589838338 30594032642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_14 : Covered 30594032642 30598226946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_15 : Covered 30598226946 30602421250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
