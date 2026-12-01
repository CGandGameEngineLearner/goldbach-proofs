import GoldbachBand06Common
import GoldbachBand06Shard1_L0_3
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_24 : Covered 68216939522 68221133826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_25 : Covered 68221133826 68225328130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_26 : Covered 68225328130 68229522434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_27 : Covered 68229522434 68233716738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_28 : Covered 68233716738 68237911042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_29 : Covered 68237911042 68242105346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_30 : Covered 68242105346 68246299650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_31 : Covered 68246299650 68250493954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
