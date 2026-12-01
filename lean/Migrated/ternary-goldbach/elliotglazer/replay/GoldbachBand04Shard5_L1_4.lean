import GoldbachBand04Common
import GoldbachBand04Shard5_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_32 : Covered 34427626498 34431820802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_33 : Covered 34431820802 34436015106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_34 : Covered 34436015106 34440209410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_35 : Covered 34440209410 34444403714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_36 : Covered 34444403714 34448598018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_37 : Covered 34448598018 34452792322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_38 : Covered 34452792322 34456986626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_39 : Covered 34456986626 34461180930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
