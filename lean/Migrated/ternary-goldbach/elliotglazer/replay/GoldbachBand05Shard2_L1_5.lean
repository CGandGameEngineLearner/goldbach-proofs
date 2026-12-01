import GoldbachBand05Common
import GoldbachBand05Shard2_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_40 : Covered 47346082818 47350277122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_41 : Covered 47350277122 47354471426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_42 : Covered 47354471426 47358665730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_43 : Covered 47358665730 47362860034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_44 : Covered 47362860034 47367054338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_45 : Covered 47367054338 47371248642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_46 : Covered 47371248642 47375442946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_47 : Covered 47375442946 47379637250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
