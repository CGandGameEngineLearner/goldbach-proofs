import GoldbachBand03Common
import GoldbachBand03Shard12_L0_2
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_16 : Covered 28454937602 28459131906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_17 : Covered 28459131906 28463326210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_18 : Covered 28463326210 28467520514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_19 : Covered 28467520514 28471714818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_20 : Covered 28471714818 28475909122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_21 : Covered 28475909122 28480103426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_22 : Covered 28480103426 28484297730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_23 : Covered 28484297730 28488492034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
