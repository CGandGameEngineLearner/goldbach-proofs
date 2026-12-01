import GoldbachBand04Common
import GoldbachBand04Shard6_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_40 : Covered 34998051842 35002246146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_41 : Covered 35002246146 35006440450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_42 : Covered 35006440450 35010634754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_43 : Covered 35010634754 35014829058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_44 : Covered 35014829058 35019023362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_45 : Covered 35019023362 35023217666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_46 : Covered 35023217666 35027411970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_47 : Covered 35027411970 35031606274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
