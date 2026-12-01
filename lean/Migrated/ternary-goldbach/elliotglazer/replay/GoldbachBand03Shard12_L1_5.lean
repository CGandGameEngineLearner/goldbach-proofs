import GoldbachBand03Common
import GoldbachBand03Shard12_L0_5
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_40 : Covered 28555600898 28559795202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_41 : Covered 28559795202 28563989506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_42 : Covered 28563989506 28568183810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_43 : Covered 28568183810 28572378114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_44 : Covered 28572378114 28576572418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_45 : Covered 28576572418 28580766722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_46 : Covered 28580766722 28584961026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_47 : Covered 28584961026 28589155330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
