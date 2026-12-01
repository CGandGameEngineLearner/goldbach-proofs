import GoldbachBand04Common
import GoldbachBand04Shard20_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr20_40 : Covered 42514244610 42518438914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_41 : Covered 42518438914 42522633218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_42 : Covered 42522633218 42526827522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_43 : Covered 42526827522 42531021826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_44 : Covered 42531021826 42535216130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_45 : Covered 42535216130 42539410434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_46 : Covered 42539410434 42543604738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_47 : Covered 42543604738 42547799042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
