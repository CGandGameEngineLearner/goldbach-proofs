import GoldbachBand04Common
import GoldbachBand04Shard4_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_0 : Covered 33756537858 33760732162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_1 : Covered 33760732162 33764926466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_2 : Covered 33764926466 33769120770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_3 : Covered 33769120770 33773315074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_4 : Covered 33773315074 33777509378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_5 : Covered 33777509378 33781703682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_6 : Covered 33781703682 33785897986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_7 : Covered 33785897986 33790092290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
