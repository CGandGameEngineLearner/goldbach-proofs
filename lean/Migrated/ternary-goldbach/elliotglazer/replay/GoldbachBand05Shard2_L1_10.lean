import GoldbachBand05Common
import GoldbachBand05Shard2_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_80 : Covered 47513854978 47518049282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_81 : Covered 47518049282 47522243586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_82 : Covered 47522243586 47526437890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_83 : Covered 47526437890 47530632194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_84 : Covered 47530632194 47534826498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_85 : Covered 47534826498 47539020802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_86 : Covered 47539020802 47543215106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_87 : Covered 47543215106 47547409410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
