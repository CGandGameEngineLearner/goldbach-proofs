import GoldbachBand05Common
import GoldbachBand05Shard12_L0_6
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_48 : Covered 52748346370 52752540674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_48 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_49 : Covered 52752540674 52756734978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_49 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_50 : Covered 52756734978 52760929282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_50 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_51 : Covered 52760929282 52765123586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_51 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_52 : Covered 52765123586 52769317890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_52 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_53 : Covered 52769317890 52773512194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_53 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_54 : Covered 52773512194 52777706498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_54 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_55 : Covered 52777706498 52781900802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_55 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
