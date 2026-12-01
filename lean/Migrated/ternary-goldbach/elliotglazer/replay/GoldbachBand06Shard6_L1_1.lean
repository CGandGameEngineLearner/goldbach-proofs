import GoldbachBand06Common
import GoldbachBand06Shard6_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_8 : Covered 70834185218 70838379522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_9 : Covered 70838379522 70842573826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_10 : Covered 70842573826 70846768130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_11 : Covered 70846768130 70850962434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_12 : Covered 70850962434 70855156738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_13 : Covered 70855156738 70859351042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_14 : Covered 70859351042 70863545346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_15 : Covered 70863545346 70867739650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
