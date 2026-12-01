import GoldbachBand03Common
import GoldbachBand03Shard17_L0_3
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_24 : Covered 31172846594 31177040898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_25 : Covered 31177040898 31181235202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_26 : Covered 31181235202 31185429506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_27 : Covered 31185429506 31189623810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_28 : Covered 31189623810 31193818114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_29 : Covered 31193818114 31198012418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_30 : Covered 31198012418 31202206722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_31 : Covered 31202206722 31206401026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
