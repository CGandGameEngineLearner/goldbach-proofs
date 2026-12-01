import GoldbachBand03Common
import GoldbachBand03Shard2_L0_3
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_24 : Covered 23119782914 23123977218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_25 : Covered 23123977218 23128171522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_26 : Covered 23128171522 23132365826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_27 : Covered 23132365826 23136560130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_28 : Covered 23136560130 23140754434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_29 : Covered 23140754434 23144948738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_30 : Covered 23144948738 23149143042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_31 : Covered 23149143042 23153337346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
