import GoldbachBand01Common
import GoldbachBand01Shard3_L0_3
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_24 : Covered 12919235586 12923429890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_25 : Covered 12923429890 12927624194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_26 : Covered 12927624194 12931818498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_27 : Covered 12931818498 12936012802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_28 : Covered 12936012802 12940207106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_29 : Covered 12940207106 12944401410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_30 : Covered 12944401410 12948595714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_31 : Covered 12948595714 12952790018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
