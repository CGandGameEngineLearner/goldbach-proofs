import GoldbachBand06Common
import GoldbachBand06Shard3_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_8 : Covered 69223572482 69227766786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_9 : Covered 69227766786 69231961090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_10 : Covered 69231961090 69236155394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_11 : Covered 69236155394 69240349698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_12 : Covered 69240349698 69244544002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_13 : Covered 69244544002 69248738306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_14 : Covered 69248738306 69252932610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_15 : Covered 69252932610 69257126914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
