import GoldbachBand05Common
import GoldbachBand05Shard9_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_32 : Covered 51070624770 51074819074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_33 : Covered 51074819074 51079013378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_34 : Covered 51079013378 51083207682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_35 : Covered 51083207682 51087401986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_36 : Covered 51087401986 51091596290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_37 : Covered 51091596290 51095790594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_38 : Covered 51095790594 51099984898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_39 : Covered 51099984898 51104179202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
