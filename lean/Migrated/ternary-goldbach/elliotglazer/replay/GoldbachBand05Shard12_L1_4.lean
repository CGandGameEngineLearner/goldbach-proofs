import GoldbachBand05Common
import GoldbachBand05Shard12_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_32 : Covered 52681237506 52685431810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_33 : Covered 52685431810 52689626114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_34 : Covered 52689626114 52693820418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_35 : Covered 52693820418 52698014722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_36 : Covered 52698014722 52702209026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_37 : Covered 52702209026 52706403330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_38 : Covered 52706403330 52710597634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_39 : Covered 52710597634 52714791938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
