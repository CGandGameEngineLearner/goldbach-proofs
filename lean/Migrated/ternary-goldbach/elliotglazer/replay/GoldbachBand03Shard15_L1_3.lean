import GoldbachBand03Common
import GoldbachBand03Shard15_L0_3
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_24 : Covered 30099104770 30103299074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_25 : Covered 30103299074 30107493378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_26 : Covered 30107493378 30111687682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_27 : Covered 30111687682 30115881986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_28 : Covered 30115881986 30120076290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_29 : Covered 30120076290 30124270594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_30 : Covered 30124270594 30128464898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_31 : Covered 30128464898 30132659202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
