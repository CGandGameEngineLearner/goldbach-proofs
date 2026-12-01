import GoldbachBand03Common
import GoldbachBand03Shard11_L0_1
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_8 : Covered 27884512258 27888706562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_9 : Covered 27888706562 27892900866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_10 : Covered 27892900866 27897095170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_11 : Covered 27897095170 27901289474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_12 : Covered 27901289474 27905483778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_13 : Covered 27905483778 27909678082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_14 : Covered 27909678082 27913872386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_15 : Covered 27913872386 27918066690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
