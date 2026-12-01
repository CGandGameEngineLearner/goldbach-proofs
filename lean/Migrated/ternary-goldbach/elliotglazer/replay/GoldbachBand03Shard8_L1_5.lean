import GoldbachBand03Common
import GoldbachBand03Shard8_L0_5
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_40 : Covered 26408117250 26412311554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_41 : Covered 26412311554 26416505858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_42 : Covered 26416505858 26420700162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_43 : Covered 26420700162 26424894466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_44 : Covered 26424894466 26429088770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_45 : Covered 26429088770 26433283074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_46 : Covered 26433283074 26437477378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_47 : Covered 26437477378 26441671682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
