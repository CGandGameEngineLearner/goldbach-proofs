import GoldbachBand04Common
import GoldbachBand04Shard14_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_16 : Covered 39192355842 39196550146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_17 : Covered 39196550146 39200744450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_18 : Covered 39200744450 39204938754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_19 : Covered 39204938754 39209133058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_20 : Covered 39209133058 39213327362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_21 : Covered 39213327362 39217521666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_22 : Covered 39217521666 39221715970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_23 : Covered 39221715970 39225910274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
