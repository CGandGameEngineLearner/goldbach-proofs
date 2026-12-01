import GoldbachBand03Common
import GoldbachBand03Shard15_L0_2
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_16 : Covered 30065550338 30069744642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_17 : Covered 30069744642 30073938946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_18 : Covered 30073938946 30078133250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_19 : Covered 30078133250 30082327554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_20 : Covered 30082327554 30086521858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_21 : Covered 30086521858 30090716162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_22 : Covered 30090716162 30094910466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_23 : Covered 30094910466 30099104770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
