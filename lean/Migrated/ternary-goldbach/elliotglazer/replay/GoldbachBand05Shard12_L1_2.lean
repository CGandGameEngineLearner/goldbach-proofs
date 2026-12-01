import GoldbachBand05Common
import GoldbachBand05Shard12_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_16 : Covered 52614128642 52618322946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_17 : Covered 52618322946 52622517250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_18 : Covered 52622517250 52626711554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_19 : Covered 52626711554 52630905858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_20 : Covered 52630905858 52635100162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_21 : Covered 52635100162 52639294466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_22 : Covered 52639294466 52643488770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_23 : Covered 52643488770 52647683074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
