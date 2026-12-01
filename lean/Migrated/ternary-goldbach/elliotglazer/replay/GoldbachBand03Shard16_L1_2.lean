import GoldbachBand03Common
import GoldbachBand03Shard16_L0_2
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_16 : Covered 30602421250 30606615554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_17 : Covered 30606615554 30610809858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_18 : Covered 30610809858 30615004162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_19 : Covered 30615004162 30619198466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_20 : Covered 30619198466 30623392770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_21 : Covered 30623392770 30627587074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_22 : Covered 30627587074 30631781378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_23 : Covered 30631781378 30635975682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
