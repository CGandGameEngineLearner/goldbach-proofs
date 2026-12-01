import GoldbachBand04Common
import GoldbachBand04Shard4_L0_15
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_120 : Covered 34259854338 34264048642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_121 : Covered 34264048642 34268242946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_122 : Covered 34268242946 34272437250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_123 : Covered 34272437250 34276631554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_124 : Covered 34276631554 34280825858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_125 : Covered 34280825858 34285020162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_126 : Covered 34285020162 34289214466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_127 : Covered 34289214466 34293408770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
