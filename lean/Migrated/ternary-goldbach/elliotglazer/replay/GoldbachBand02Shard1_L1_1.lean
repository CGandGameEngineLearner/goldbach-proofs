import GoldbachBand02Common
import GoldbachBand02Shard1_L0_1
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_8 : Covered 16073352194 16077546498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_9 : Covered 16077546498 16081740802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_10 : Covered 16081740802 16085935106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_11 : Covered 16085935106 16090129410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_12 : Covered 16090129410 16094323714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_13 : Covered 16094323714 16098518018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_14 : Covered 16098518018 16102712322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_15 : Covered 16102712322 16106906626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
