import GoldbachBand04Common
import GoldbachBand04Shard25_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_40 : Covered 45198599170 45202793474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_41 : Covered 45202793474 45206987778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_42 : Covered 45206987778 45211182082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_43 : Covered 45211182082 45215376386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_44 : Covered 45215376386 45219570690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_45 : Covered 45219570690 45223764994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_46 : Covered 45223764994 45227959298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_47 : Covered 45227959298 45232153602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
