import GoldbachBand06Common
import GoldbachBand06Shard9_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_8 : Covered 72444797954 72448992258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_9 : Covered 72448992258 72453186562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_10 : Covered 72453186562 72457380866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_11 : Covered 72457380866 72461575170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_12 : Covered 72461575170 72465769474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_13 : Covered 72465769474 72469963778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_14 : Covered 72469963778 72474158082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_15 : Covered 72474158082 72478352386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
