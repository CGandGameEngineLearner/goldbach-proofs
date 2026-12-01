import GoldbachBand05Common
import GoldbachBand05Shard27_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr27_8 : Covered 60633637890 60637832194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r27_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr27_9 : Covered 60637832194 60642026498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r27_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr27_10 : Covered 60642026498 60646220802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r27_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr27_11 : Covered 60646220802 60650415106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r27_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr27_12 : Covered 60650415106 60654609410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r27_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr27_13 : Covered 60654609410 60658803714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r27_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr27_14 : Covered 60658803714 60662998018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r27_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr27_15 : Covered 60662998018 60667192322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r27_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
