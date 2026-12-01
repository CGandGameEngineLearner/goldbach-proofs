import GoldbachBand06Common
import GoldbachBand06Shard45_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr45_40 : Covered 91906368514 91910562818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_41 : Covered 91910562818 91914757122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_42 : Covered 91914757122 91918951426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_43 : Covered 91918951426 91923145730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_44 : Covered 91923145730 91927340034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_45 : Covered 91927340034 91931534338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_46 : Covered 91931534338 91935728642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_47 : Covered 91935728642 91939922946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
