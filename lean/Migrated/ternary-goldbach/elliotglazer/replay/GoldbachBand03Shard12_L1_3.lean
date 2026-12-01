import GoldbachBand03Common
import GoldbachBand03Shard12_L0_3
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_24 : Covered 28488492034 28492686338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_25 : Covered 28492686338 28496880642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_26 : Covered 28496880642 28501074946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_27 : Covered 28501074946 28505269250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_28 : Covered 28505269250 28509463554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_29 : Covered 28509463554 28513657858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_30 : Covered 28513657858 28517852162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_31 : Covered 28517852162 28522046466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
