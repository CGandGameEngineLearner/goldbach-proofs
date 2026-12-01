import GoldbachBand03Common
import GoldbachBand03Shard9_L0_2
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_16 : Covered 26844324866 26848519170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_17 : Covered 26848519170 26852713474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_18 : Covered 26852713474 26856907778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_19 : Covered 26856907778 26861102082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_20 : Covered 26861102082 26865296386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_21 : Covered 26865296386 26869490690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_22 : Covered 26869490690 26873684994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_23 : Covered 26873684994 26877879298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
