import GoldbachBand05Common
import GoldbachBand05Shard12_L0_3
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_24 : Covered 52647683074 52651877378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_25 : Covered 52651877378 52656071682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_26 : Covered 52656071682 52660265986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_27 : Covered 52660265986 52664460290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_28 : Covered 52664460290 52668654594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_29 : Covered 52668654594 52672848898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_30 : Covered 52672848898 52677043202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_31 : Covered 52677043202 52681237506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
