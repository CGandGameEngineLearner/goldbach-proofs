import GoldbachBand01Common
import GoldbachBand01Shard2_L0_3
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_24 : Covered 12382364674 12386558978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_25 : Covered 12386558978 12390753282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_26 : Covered 12390753282 12394947586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_27 : Covered 12394947586 12399141890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_28 : Covered 12399141890 12403336194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_29 : Covered 12403336194 12407530498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_30 : Covered 12407530498 12411724802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_31 : Covered 12411724802 12415919106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
