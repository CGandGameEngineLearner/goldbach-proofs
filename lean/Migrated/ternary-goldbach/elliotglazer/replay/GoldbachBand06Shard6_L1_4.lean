import GoldbachBand06Common
import GoldbachBand06Shard6_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_32 : Covered 70934848514 70939042818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_33 : Covered 70939042818 70943237122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_34 : Covered 70943237122 70947431426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_35 : Covered 70947431426 70951625730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_36 : Covered 70951625730 70955820034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_37 : Covered 70955820034 70960014338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_38 : Covered 70960014338 70964208642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_39 : Covered 70964208642 70968402946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
