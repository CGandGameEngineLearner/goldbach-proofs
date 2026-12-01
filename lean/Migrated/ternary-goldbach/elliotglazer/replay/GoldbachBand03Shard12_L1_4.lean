import GoldbachBand03Common
import GoldbachBand03Shard12_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_32 : Covered 28522046466 28526240770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_33 : Covered 28526240770 28530435074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_34 : Covered 28530435074 28534629378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_35 : Covered 28534629378 28538823682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_36 : Covered 28538823682 28543017986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_37 : Covered 28543017986 28547212290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_38 : Covered 28547212290 28551406594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_39 : Covered 28551406594 28555600898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
