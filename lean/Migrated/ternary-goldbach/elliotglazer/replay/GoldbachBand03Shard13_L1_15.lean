import GoldbachBand03Common
import GoldbachBand03Shard13_L0_15
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_120 : Covered 29428016130 29432210434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_121 : Covered 29432210434 29436404738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_122 : Covered 29436404738 29440599042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_123 : Covered 29440599042 29444793346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_124 : Covered 29444793346 29448987650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_125 : Covered 29448987650 29453181954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_126 : Covered 29453181954 29457376258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_127 : Covered 29457376258 29461570562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
