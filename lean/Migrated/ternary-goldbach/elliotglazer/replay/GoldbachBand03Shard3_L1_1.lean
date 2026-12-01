import GoldbachBand03Common
import GoldbachBand03Shard3_L0_1
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_8 : Covered 23589544962 23593739266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_9 : Covered 23593739266 23597933570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_10 : Covered 23597933570 23602127874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_11 : Covered 23602127874 23606322178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_12 : Covered 23606322178 23610516482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_13 : Covered 23610516482 23614710786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_14 : Covered 23614710786 23618905090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_15 : Covered 23618905090 23623099394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
