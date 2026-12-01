import GoldbachBand03Common
import GoldbachBand03Shard4_L0_5
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_40 : Covered 24260633602 24264827906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_41 : Covered 24264827906 24269022210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_42 : Covered 24269022210 24273216514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_43 : Covered 24273216514 24277410818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_44 : Covered 24277410818 24281605122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_45 : Covered 24281605122 24285799426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_46 : Covered 24285799426 24289993730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_47 : Covered 24289993730 24294188034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
