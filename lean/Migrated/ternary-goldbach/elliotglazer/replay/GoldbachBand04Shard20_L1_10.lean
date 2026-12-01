import GoldbachBand04Common
import GoldbachBand04Shard20_L0_10
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr20_80 : Covered 42682016770 42686211074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_81 : Covered 42686211074 42690405378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_82 : Covered 42690405378 42694599682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_83 : Covered 42694599682 42698793986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_84 : Covered 42698793986 42702988290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_85 : Covered 42702988290 42707182594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_86 : Covered 42707182594 42711376898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_87 : Covered 42711376898 42715571202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
