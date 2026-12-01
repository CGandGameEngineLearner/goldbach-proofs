import GoldbachBand04Common
import GoldbachBand04Shard3_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_0 : Covered 33219666946 33223861250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_1 : Covered 33223861250 33228055554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_2 : Covered 33228055554 33232249858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_3 : Covered 33232249858 33236444162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_4 : Covered 33236444162 33240638466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_5 : Covered 33240638466 33244832770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_6 : Covered 33244832770 33249027074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_7 : Covered 33249027074 33253221378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
