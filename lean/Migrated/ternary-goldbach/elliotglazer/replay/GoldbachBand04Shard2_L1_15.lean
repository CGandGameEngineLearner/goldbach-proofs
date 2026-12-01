import GoldbachBand04Common
import GoldbachBand04Shard2_L0_15
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_120 : Covered 33186112514 33190306818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_121 : Covered 33190306818 33194501122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_122 : Covered 33194501122 33198695426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_123 : Covered 33198695426 33202889730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_124 : Covered 33202889730 33207084034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_125 : Covered 33207084034 33211278338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_126 : Covered 33211278338 33215472642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_127 : Covered 33215472642 33219666946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
