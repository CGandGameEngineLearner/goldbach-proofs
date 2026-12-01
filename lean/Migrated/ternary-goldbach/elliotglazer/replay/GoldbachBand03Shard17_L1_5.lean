import GoldbachBand03Common
import GoldbachBand03Shard17_L0_5
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_40 : Covered 31239955458 31244149762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_41 : Covered 31244149762 31248344066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_42 : Covered 31248344066 31252538370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_43 : Covered 31252538370 31256732674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_44 : Covered 31256732674 31260926978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_45 : Covered 31260926978 31265121282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_46 : Covered 31265121282 31269315586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_47 : Covered 31269315586 31273509890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
